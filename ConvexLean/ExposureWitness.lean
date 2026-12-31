import ConvexLean.FarthestSubsets

/-! Choose an exposing direction from a returned cyclic boundary. -/
namespace ConvexLean.ExposedSubsets

open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n}

def directionAtHead (P : Input n) (p : Fin n) : List (Fin n) → Point
  | [] => (1, 0)
  | [q] => P.pt p - P.pt q
  | q :: r :: rest => rightNormal (P.pt ((r :: rest).getLast?.getD q)) (P.pt q)

theorem directionAtHead_correct {p : Fin n} {tail : List (Fin n)} (h : CCW P (p :: tail))
    (hN : (p :: tail).Nodup) : Exposes P (p :: tail).toFinset p (directionAtHead P p tail) := by
  cases tail using List.reverseRecOn with
  | nil =>
    intro q hq hNe
    exact (hNe (by simpa using hq)).elim
  | append_singleton init a =>
    cases init with
    | nil =>
      have hpa : p ≠ a := by simpa using (List.nodup_cons.mp hN).1
      exact exposes_pair hpa
    | cons b rest =>
      have hRot := ccw_append_comm (l := p :: b :: rest) (r := [a]) h
      have hSet : (p :: ((b :: rest) ++ [a])).toFinset = (a :: p :: b :: rest).toFinset := by
        ext v
        simp [or_left_comm]
      rw [hSet]
      cases rest with
      | nil => simpa [directionAtHead] using exposes_middle hRot
      | cons c cs =>
        have hLast : (((c :: cs) ++ [a]).getLast?).getD b = a := by
          rw [List.getLast?_append]
          rfl
        have hDir : directionAtHead P p ((b :: c :: cs) ++ [a]) = rightNormal (P.pt a) (P.pt b) := by
          change rightNormal (P.pt ((((c :: cs) ++ [a]).getLast?).getD b)) (P.pt b) = _
          rw [hLast]
        rw [hDir]
        exact exposes_middle hRot

def rotateAt (vs : List (Fin n)) (i : Fin vs.length) : List (Fin n) := vs.drop i.val ++ vs.take i.val

theorem rotateAt_cons (vs : List (Fin n)) (i : Fin vs.length) : rotateAt vs i = vs[i.val] :: (rotateAt vs i).tail := by
  unfold rotateAt
  rw [List.drop_eq_getElem_cons i.isLt]
  rfl

def directionAt (P : Input n) (vs : List (Fin n)) (i : Fin vs.length) : Point :=
  directionAtHead P vs[i.val] (rotateAt vs i).tail

theorem directionAt_correct (vs : List (Fin n)) (i : Fin vs.length) (h : CCW P vs) (hN : vs.Nodup) :
    Exposes P vs.toFinset vs[i.val] (directionAt P vs i) := by
  have hC : CCW P (vs.take i.val ++ vs.drop i.val) := by rwa [List.take_append_drop]
  have hRot : CCW P (rotateAt vs i) := ccw_append_comm hC
  have hPerm : (rotateAt vs i).Perm vs := by
    unfold rotateAt
    simpa only [List.take_append_drop] using
      (List.perm_append_comm : (vs.drop i.val ++ vs.take i.val).Perm (vs.take i.val ++ vs.drop i.val))
  have hNo := hPerm.nodup_iff.mpr hN
  rw [rotateAt_cons vs i] at hRot hNo
  have hDirection := directionAtHead_correct hRot hNo
  have hSet : (vs[i.val] :: (rotateAt vs i).tail).toFinset = vs.toFinset := by
    rw [← rotateAt_cons vs i]
    exact List.toFinset_eq_of_perm _ _ hPerm
  exact hSet ▸ hDirection

def farthestAt (P : Input n) (vs : List (Fin n)) (i : Fin vs.length) : Counted (Fin n × Point) :=
  let p := vs[i.val]
  let z := farthestWitness P vs p (directionAt P vs i)
  ⟨(p, z), 90 * vs.length + 20⟩

theorem farthestAt_correct (P : Input n) (vs : List (Fin n)) (i : Fin vs.length)
    (h : CCW P vs) (hN : vs.Nodup) : StrictFarthest P vs.toFinset (farthestAt P vs i).out.1 (farthestAt P vs i).out.2 :=
  farthestWitness_correct vs _ _ (directionAt_correct vs i h hN)

def selectedFarthest (P : Input n) (method : StartWindows.TestMethod) : Counted (List (Fin n × Point)) :=
  let optimum := FastOrdinary.run P method
  let vs := optimum.out
  ⟨(List.finRange vs.length).map (fun i => (farthestAt P vs i).out),
    optimum.steps + vs.length * (90 * vs.length + 24) + 4⟩

theorem selectedFarthest_correct (P : Input n) (method : StartWindows.TestMethod) :
    let vs := (FastOrdinary.run P method).out
    ((selectedFarthest P method).out.map Prod.fst = vs) ∧
      ∀ p z, (p, z) ∈ (selectedFarthest P method).out → z ∈ interior (farthestCell P vs.toFinset p) := by
  intro vs
  have h := FastOrdinary.run_optimal P method
  constructor
  · simp [selectedFarthest, farthestAt, List.map_map, Function.comp_def, vs]
  · intro p z hp
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hp
    have hF := (congrArg (fun e : Fin n × Point => StrictFarthest P vs.toFinset e.1 e.2) hi).mp
      (farthestAt_correct P vs i h.order h.nodup)
    exact interior_farthestCell_iff.mpr hF

theorem selectedFarthest_steps (P : Input n) (method : StartWindows.TestMethod) :
    (selectedFarthest P method).steps ≤ (FastOrdinary.run P method).steps + n * (90 * n + 24) + 4 := by
  let result := FastOrdinary.run P method
  have hN := (FastOrdinary.run_optimal P method).nodup
  have hCard := result.out.toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup hN, Fintype.card_fin] at hCard
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hCard
    (Nat.add_le_add_right (Nat.mul_le_mul_left 90 hCard) _)) _) _

end
end ConvexLean.ExposedSubsets
