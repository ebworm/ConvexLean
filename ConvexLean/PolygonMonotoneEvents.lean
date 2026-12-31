import ConvexLean.PolygonTriangulationCertified

/-! Classified vertex events and exact lower-edge changes for an x-monotone decomposition. -/

namespace ConvexLean.PolygonVisibility

open Cost (Counted)
noncomputable section

inductive MonotoneVertexKind
  | start | finish | split | merge | replaceLower | queryLower
  deriving DecidableEq

def monotoneVertexKind {n : ℕ} (P : Input n) (boundary : Equiv.Perm (Fin n)) (v : Fin n) : MonotoneVertexKind :=
  let p := P.pt (boundary.symm v)
  let q := P.pt (boundary v)
  let x := P.pt v
  if x.1 < p.1 then
    if x.1 < q.1 then
      if 0 < orient p x q then .start else .split
    else .queryLower
  else if q.1 < x.1 then
    if 0 < orient p x q then .finish else .merge
  else .replaceLower

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem monotoneVertexKind_signature (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n) :
    let p := P.pt (B.next.symm v)
    let q := P.pt (B.next v)
    let x := P.pt v
    match monotoneVertexKind P B.next v with
    | .start => x.1 < p.1 ∧ x.1 < q.1 ∧ 0 < orient p x q
    | .split => x.1 < p.1 ∧ x.1 < q.1 ∧ orient p x q < 0
    | .finish => p.1 < x.1 ∧ q.1 < x.1 ∧ 0 < orient p x q
    | .merge => p.1 < x.1 ∧ q.1 < x.1 ∧ orient p x q < 0
    | .replaceLower => p.1 < x.1 ∧ x.1 < q.1
    | .queryLower => q.1 < x.1 ∧ x.1 < p.1 := by
  dsimp only [monotoneVertexKind]
  have hp : (P.pt (B.next.symm v)).1 ≠ (P.pt v).1 := fun he => S.distinctEndpoints _ (B.incoming v) (hX he)
  have hq : (P.pt v).1 ≠ (P.pt (B.next v)).1 := fun he => S.distinctEndpoints _ (B.outgoing v) (hX he)
  have hTurn := hGP _ _ _ (S.distinctEndpoints _ (B.incoming v)) (B.distinctNeighbors v)
    (S.distinctEndpoints _ (B.outgoing v))
  by_cases hP : (P.pt v).1 < (P.pt (B.next.symm v)).1
  · by_cases hQ : (P.pt v).1 < (P.pt (B.next v)).1
    · by_cases ht : 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v))
      · simp only [ite_eq_left hP, ite_eq_left hQ, ite_eq_left ht]
        exact ⟨hP, hQ, ht⟩
      · simp only [ite_eq_left hP, ite_eq_left hQ, ite_eq_right ht]
        exact ⟨hP, hQ, lt_of_le_of_ne (le_of_not_gt ht) hTurn⟩
    · simp only [ite_eq_left hP, ite_eq_right hQ]
      exact ⟨lt_of_le_of_ne (le_of_not_gt hQ) hq.symm, hP⟩
  · have hPrev := lt_of_le_of_ne (le_of_not_gt hP) hp
    by_cases hQ : (P.pt (B.next v)).1 < (P.pt v).1
    · by_cases ht : 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v))
      · simp only [ite_eq_right hP, ite_eq_left hQ, ite_eq_left ht]
        exact ⟨hPrev, hQ, ht⟩
      · simp only [ite_eq_right hP, ite_eq_left hQ, ite_eq_right ht]
        exact ⟨hPrev, hQ, lt_of_le_of_ne (le_of_not_gt ht) hTurn⟩
    · simp only [ite_eq_right hP, ite_eq_right hQ]
      exact ⟨hPrev, lt_of_le_of_ne (le_of_not_gt hQ) hq⟩

def lowerActiveBefore (P : Input n) (next : Fin n → Fin n) (x : ℝ) (e : Fin n) : Prop :=
    (P.pt e).1 < x ∧ x ≤ (P.pt (next e)).1

def lowerActiveAfter (P : Input n) (next : Fin n → Fin n) (x : ℝ) (e : Fin n) : Prop :=
    (P.pt e).1 ≤ x ∧ x < (P.pt (next e)).1

theorem lowerActive_cross_vertex (P : Input n) (next : Fin n → Fin n)
    (hX : Function.Injective fun i => (P.pt i).1) (v e : Fin n) :
    lowerActiveAfter P next (P.pt v).1 e ↔
      (e = v ∧ (P.pt v).1 < (P.pt (next v)).1) ∨
      (lowerActiveBefore P next (P.pt v).1 e ∧ next e ≠ v) := by
  unfold lowerActiveBefore lowerActiveAfter
  constructor
  · rintro ⟨hLeft, hRight⟩
    rcases lt_or_eq_of_le hLeft with hLt | hEq
    · exact Or.inr ⟨⟨hLt, hRight.le⟩, fun he => hRight.ne (congrArg (fun i => (P.pt i).1) he).symm⟩
    · have he := hX hEq
      exact Or.inl ⟨he, he ▸ hRight⟩
  · rintro (⟨rfl, hRight⟩ | ⟨⟨hLeft, hRight⟩, hNe⟩)
    · exact ⟨le_rfl, hRight⟩
    · exact ⟨hLeft.le, lt_of_le_of_ne hRight (fun he => hNe (hX he.symm))⟩

private def eventLE (P : Input n) (a b : Fin n) : Bool := decide ((P.pt a).1 ≤ (P.pt b).1)

def prepareMonotoneEvents (P : Input n) (boundary : Equiv.Perm (Fin n)) :
    Counted (List (Fin n × MonotoneVertexKind)) :=
  let sorted := Cost.sort (eventLE P) 8 (List.finRange n)
  ⟨sorted.out.map fun v => (v, monotoneVertexKind P boundary v), sorted.steps + 64 * n + 8⟩

theorem prepareMonotoneEvents_verified (P : Input n) (boundary : Equiv.Perm (Fin n))
    (hX : Function.Injective fun i => (P.pt i).1) :
    let r := prepareMonotoneEvents P boundary
    (r.out.map Prod.fst).Perm (List.finRange n) ∧
    r.out.Pairwise (fun a b => (P.pt a.1).1 < (P.pt b.1).1) ∧
    (∀ v k, (v,k) ∈ r.out → k = monotoneVertexKind P boundary v) ∧
    r.steps ≤ 104 * (n.log2 + 2) * max 1 n + 64 * n + 8 := by
  let sorted := Cost.sort (eventLE P) 8 (List.finRange n)
  have hPerm := Cost.sort_perm (eventLE P) 8 (List.finRange n)
  have hNo := hPerm.nodup_iff.mpr (List.nodup_finRange n)
  have hOrder := Cost.sort_pairwise (eventLE P) 8 (List.finRange n)
    (fun _ _ _ a b => decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b)))
    (fun a b => by rcases le_total (P.pt a).1 (P.pt b).1 with h | h <;> simp [eventLE, h])
  have hStrict (vs : List (Fin n)) (hLE : vs.Pairwise (fun a b => eventLE P a b)) (hNo : vs.Nodup) :
      vs.Pairwise (fun a b => (P.pt a).1 < (P.pt b).1) := by
    induction vs with
    | nil => exact .nil
    | cons a vs ih =>
      obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hLE
      obtain ⟨ha, hN⟩ := List.nodup_cons.mp hNo
      exact List.pairwise_cons.mpr ⟨fun b hb =>
        lt_of_le_of_ne (of_decide_eq_true (hHead _ hb)) (fun he => ha ((hX he).symm ▸ hb)), ih hTail hN⟩
  have hSorted := hStrict sorted.out hOrder hNo
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [prepareMonotoneEvents, List.map_map, Function.comp_def, List.map_id_fun', id_eq] using hPerm
  · exact (List.pairwise_map.mpr hSorted)
  · intro v k hk
    obtain ⟨u, _, hEq⟩ := List.mem_map.mp hk
    cases hEq
    rfl
  · have hCost := Cost.sort_steps_log (eventLE P) 8 (List.finRange n)
    have hCost' : sorted.steps ≤ 104 * (n.log2 + 2) * max 1 n := by simpa using hCost
    exact Nat.add_le_add_right (Nat.add_le_add_right hCost' _) _

end
end ConvexLean.PolygonVisibility
