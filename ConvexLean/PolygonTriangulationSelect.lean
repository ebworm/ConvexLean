import ConvexLean.PolygonTriangulationDiagonal
import ConvexLean.PolygonBoundaryOrder

/-! The leftmost-corner split chooses its visible diagonal in a linear scan. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open Projection (GeneralPosition triangle mem_interior_triangle_iff)
open scoped Classical

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

private def insideCorner (P : Input n) (p a b i : Fin n) : Prop :=
  0 < orient (P.pt p) (P.pt a) (P.pt i) ∧ 0 < orient (P.pt a) (P.pt b) (P.pt i) ∧
    0 < orient (P.pt b) (P.pt p) (P.pt i)

private def scanCorner (P : Input n) (p a b : Fin n) : List (Fin n) → Counted (Option (Fin n))
  | [] => ⟨none, 4⟩
  | i :: rest =>
    let tail := scanCorner P p a b rest
    let answer := if insideCorner P p a b i then
      match tail.out with
      | none => some i
      | some j => if orient (P.pt a) (P.pt b) (P.pt i) ≤ orient (P.pt a) (P.pt b) (P.pt j) then some j else some i
    else tail.out
    ⟨answer, tail.steps + 64⟩

private theorem scanCorner_steps (P : Input n) (p a b : Fin n) (ids : List (Fin n)) :
    (scanCorner P p a b ids).steps = 64 * ids.length + 4 := by
  induction ids with
  | nil => rfl
  | cons i rest ih => simp only [scanCorner, ih, List.length_cons, Nat.mul_succ]

private theorem scanCorner_correct (P : Input n) (p a b : Fin n) (ids : List (Fin n)) :
    match (scanCorner P p a b ids).out with
    | none => ∀ i ∈ ids, ¬ insideCorner P p a b i
    | some w => w ∈ ids ∧ insideCorner P p a b w ∧
      ∀ v ∈ ids, insideCorner P p a b v → orient (P.pt a) (P.pt b) (P.pt v) ≤ orient (P.pt a) (P.pt b) (P.pt w) := by
  induction ids with
  | nil => simp [scanCorner]
  | cons i rest ih =>
    by_cases hI : insideCorner P p a b i
    · cases hTail : (scanCorner P p a b rest).out with
      | none =>
        rw [hTail] at ih
        simp only [scanCorner, ite_eq_left hI, hTail]
        refine ⟨List.mem_cons_self, hI, ?_⟩
        intro v hv hV
        rcases List.mem_cons.mp hv with rfl | hRest
        · exact le_rfl
        · exact (ih _ hRest hV).elim
      | some w =>
        rw [hTail] at ih
        obtain ⟨hw, hW, hMax⟩ := ih
        by_cases hLe : orient (P.pt a) (P.pt b) (P.pt i) ≤ orient (P.pt a) (P.pt b) (P.pt w)
        · simp only [scanCorner, ite_eq_left hI, hTail, ite_eq_left hLe]
          refine ⟨List.mem_cons_of_mem _ hw, hW, ?_⟩
          intro v hv hV
          exact (List.mem_cons.mp hv).elim (fun he => he.symm ▸ hLe) (fun h => hMax v h hV)
        · simp only [scanCorner, ite_eq_left hI, hTail, ite_eq_right hLe]
          refine ⟨List.mem_cons_self, hI, ?_⟩
          intro v hv hV
          exact (List.mem_cons.mp hv).elim (fun he => he.symm ▸ le_rfl) (fun h => (hMax v h hV).trans (le_of_not_ge hLe))
    · cases hTail : (scanCorner P p a b rest).out with
      | none =>
        rw [hTail] at ih
        simp only [scanCorner, ite_eq_right hI, hTail]
        intro v hv
        exact (List.mem_cons.mp hv).elim (fun he => he.symm ▸ hI) (ih v)
      | some w =>
        rw [hTail] at ih
        obtain ⟨hw, hW, hMax⟩ := ih
        simp only [scanCorner, ite_eq_right hI, hTail]
        refine ⟨List.mem_cons_of_mem _ hw, hW, ?_⟩
        intro v hv hV
        exact (List.mem_cons.mp hv).elim (fun he => (hI (he ▸ hV)).elim) (fun h => hMax v h hV)

def selectCornerDiagonal (P : Input n) (p a b : Fin n) : Counted (Fin n × Fin n) :=
  let result := scanCorner P p a b (List.finRange n)
  ⟨result.out.elim (a, b) (fun w => (p, w)), result.steps + 8 * n + 8⟩

theorem selectCornerDiagonal_verified (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood) (hGP : GeneralPosition P)
    (hCompact : IsCompact R) (p : Fin n) (hMin : ∀ v ≠ p, (P.pt p).1 < (P.pt v).1)
    (hCycle : B.next (B.next p) ≠ B.next.symm p) :
    let result := selectCornerDiagonal P p (B.next p) (B.next.symm p)
    result.out.1 ≠ result.out.2 ∧ result.out ∉ S.sides ∧ result.out.swap ∉ S.sides ∧
      openSegment ℝ (P.pt result.out.1) (P.pt result.out.2) ⊆ interior R ∧ result.steps ≤ 72 * n + 12 := by
  let a := B.next p
  let b := B.next.symm p
  have hTurn : 0 < orient (P.pt p) (P.pt a) (P.pt b) := by
    rw [← orient_cycle (P.pt b) (P.pt p) (P.pt a)]
    exact B.leftmost_turn hLeft hGP hCompact p hMin
  have hIn (v : Fin n) : P.pt v ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b)) ↔ insideCorner P p a b v :=
    mem_interior_triangle_iff hTurn
  have hRead := scanCorner_correct P p a b (List.finRange n)
  have hSteps := scanCorner_steps P p a b (List.finRange n)
  rw [List.length_finRange] at hSteps
  intro result
  have hCost : result.steps ≤ 72 * n + 12 := by
    change (scanCorner P p a b (List.finRange n)).steps + 8 * n + 8 ≤ _
    omega
  cases stopped : (scanCorner P p a b (List.finRange n)).out with
  | none =>
    rw [stopped] at hRead
    have hEmpty (v : Fin n) : P.pt v ∉ interior (triangle (P.pt p) (P.pt a) (P.pt b)) :=
      fun hv => hRead v (List.mem_finRange _) ((hIn v).mp hv)
    obtain ⟨hNe, hForward, hReverse, hInterior⟩ := B.corner_base_interior hLeft hGP p hTurn hCycle hEmpty
    have hOut : result.out = (a, b) := by
      change ((scanCorner P p a b (List.finRange n)).out.elim (a, b) (fun w => (p, w))) = _
      rw [stopped]
      rfl
    rw [hOut]
    exact ⟨hNe, hForward, hReverse, hInterior, hCost⟩
  | some w =>
    rw [stopped] at hRead
    obtain ⟨_, hCorner, hMax⟩ := hRead
    have hw := (hIn w).mpr hCorner
    have hSee := visible_max_interior_vertex S.toBoundaryModel (B.corner_radialSafe hLeft hGP p hTurn) hTurn hw
      (fun v hv => hMax v (List.mem_finRange _) ((hIn v).mp hv))
    obtain ⟨hNe, hForward, hReverse, hInterior⟩ := B.corner_spoke_interior hGP hTurn hw hSee
    have hOut : result.out = (p, w) := by
      change ((scanCorner P p a b (List.finRange n)).out.elim (a, b) (fun w => (p, w))) = _
      rw [stopped]
      rfl
    rw [hOut]
    exact ⟨hNe, hForward, hReverse, hInterior, hCost⟩

private def scanLeftmost (P : Input n) : List (Fin n) → Fin n → Counted (Fin n)
  | [], chosen => ⟨chosen, 4⟩
  | i :: rest, chosen =>
    let next := if (P.pt i).1 < (P.pt chosen).1 then i else chosen
    let output := scanLeftmost P rest next
    ⟨output.out, output.steps + 16⟩

private theorem scanLeftmost_verified (P : Input n) (ids : List (Fin n)) (chosen : Fin n) :
    let result := scanLeftmost P ids chosen
    (P.pt result.out).1 ≤ (P.pt chosen).1 ∧ (∀ v ∈ ids, (P.pt result.out).1 ≤ (P.pt v).1) ∧
      result.steps = 16 * ids.length + 4 := by
  induction ids generalizing chosen with
  | nil => simp [scanLeftmost]
  | cons i rest ih =>
    by_cases h : (P.pt i).1 < (P.pt chosen).1
    · obtain ⟨hSeed, hRest, hSteps⟩ := ih i
      simp only [scanLeftmost, ite_eq_left h, List.length_cons, Nat.mul_succ, hSteps]
      exact ⟨hSeed.trans h.le, fun v hv => (List.mem_cons.mp hv).elim (fun he => he.symm ▸ hSeed) (hRest v), True.intro⟩
    · obtain ⟨hSeed, hRest, hSteps⟩ := ih chosen
      simp only [scanLeftmost, ite_eq_right h, List.length_cons, Nat.mul_succ, hSteps]
      exact ⟨hSeed, fun v hv => (List.mem_cons.mp hv).elim (fun he => he.symm ▸ (hSeed.trans (le_of_not_gt h))) (hRest v), True.intro⟩

private theorem advance_three_ne (hn : 3 < n) (i : Fin n) :
    ParentJournal.advance (ParentJournal.advance (ParentJournal.advance i)) ≠ i := by
  intro he
  have hVal := congrArg Fin.val he
  simp only [ParentJournal.advance, Nat.mod_add_mod] at hVal
  have hVal' : (i.val + 3) % n = i.val := hVal
  have hi := i.isLt
  by_cases hSmall : i.val + 3 < n
  · rw [Nat.mod_eq_of_lt hSmall] at hVal'
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val + 3), Nat.mod_eq_of_lt (by omega : i.val + 3 - n < n)] at hVal'
    omega

theorem PolygonSides.CyclicBoundary.no_three_cycle [NeZero n] (B : S.CyclicBoundary) (hn : 3 < n)
    (order : Fin n ≃ Fin n) (hOrder : (ParentJournal.BoundaryOrder.ofEnumeration order (by omega : 1 < n)).next = B.next)
    (p : Fin n) : B.next (B.next p) ≠ B.next.symm p := by
  let i := order.symm p
  have hi : order i = p := order.apply_symm_apply p
  intro he
  have hThird : B.next (B.next (B.next p)) = p := (congrArg B.next he).trans (B.next.apply_symm_apply p)
  have hNext (j : Fin n) : B.next (order j) = order (ParentJournal.advance j) :=
    (congrFun hOrder (order j)).symm.trans (ParentJournal.BoundaryOrder.ofEnumeration_next order (by omega) j)
  rw [← hi, hNext, hNext, hNext] at hThird
  exact advance_three_ne hn i (order.injective hThird)

def selectPolygonDiagonal (P : Input n) (next previous : Vector (Fin n) n) (hn : 0 < n) : Counted (Fin n × Fin n) :=
  let left := scanLeftmost P (List.finRange n) ⟨0, hn⟩
  let split := selectCornerDiagonal P left.out (next.get left.out) (previous.get left.out)
  ⟨split.out, left.steps + split.steps + 8 * n + 12⟩

theorem selectPolygonDiagonal_steps (P : Input n) (next previous : Vector (Fin n) n) (hn : 0 < n) :
    (selectPolygonDiagonal P next previous hn).steps = 96 * n + 28 := by
  let left := scanLeftmost P (List.finRange n) ⟨0, hn⟩
  have hLeft := (scanLeftmost_verified P (List.finRange n) ⟨0, hn⟩).2.2
  have hCut := scanCorner_steps P left.out (next.get left.out) (previous.get left.out) (List.finRange n)
  rw [List.length_finRange] at hLeft hCut
  change left.steps = _ at hLeft
  change left.steps + ((scanCorner P left.out (next.get left.out) (previous.get left.out) (List.finRange n)).steps + 8 * n + 8) +
    8 * n + 12 = _
  omega

theorem selectPolygonDiagonal_verified [NeZero n] (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood) (hGP : GeneralPosition P)
    (hCompact : IsCompact R) (hX : Function.Injective fun v => (P.pt v).1) (hn : 3 < n)
    (order : Fin n ≃ Fin n) (hOrder : (ParentJournal.BoundaryOrder.ofEnumeration order (by omega : 1 < n)).next = B.next)
    (next previous : Vector (Fin n) n) (hNext : next.get = B.next) (hPrev : previous.get = B.next.symm) :
    let result := selectPolygonDiagonal P next previous (by omega)
    result.out.1 ≠ result.out.2 ∧ result.out ∉ S.sides ∧ result.out.swap ∉ S.sides ∧
      openSegment ℝ (P.pt result.out.1) (P.pt result.out.2) ⊆ interior R ∧ result.steps ≤ 96 * n + 28 := by
  let left := scanLeftmost P (List.finRange n) ⟨0, by omega⟩
  obtain ⟨_, hMin, hSteps⟩ := scanLeftmost_verified P (List.finRange n) ⟨0, by omega⟩
  have hMin' (v : Fin n) (hv : v ≠ left.out) : (P.pt left.out).1 < (P.pt v).1 :=
    (hMin v (List.mem_finRange _)).lt_of_ne (fun he => hv (hX he.symm))
  have h := selectCornerDiagonal_verified B hLeft hGP hCompact left.out hMin' (B.no_three_cycle hn order hOrder left.out)
  unfold selectPolygonDiagonal
  change (_ ∧ _ ∧ _ ∧ _ ∧ left.steps + (selectCornerDiagonal P left.out (next.get left.out) (previous.get left.out)).steps +
    8 * n + 12 ≤ 96 * n + 28)
  rw [hNext, hPrev]
  obtain ⟨hNe, hForward, hBackward, hInner, hCost⟩ := h
  refine ⟨hNe, hForward, hBackward, hInner, ?_⟩
  rw [List.length_finRange] at hSteps
  change left.steps = _ at hSteps
  omega

end
end ConvexLean.PolygonVisibility
