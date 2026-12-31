import ConvexLean.EmptyReduction
import ConvexLean.EmptyCoordinates
import ConvexLean.Solve
import Mathlib.Data.Finset.Powerset

/-! An exact exhaustive baseline for the empty branch. It uses the
    verified terrain-clique characterization for every anchor. -/
noncomputable section
namespace ConvexLean.EmptySolve

open Projection
variable {n : ℕ}

private def polarLE (P : Input n) (p : Fin n) (a b : RightVertex P p) : Prop :=
  (terrainPoint P p a).1 ≤ (terrainPoint P p b).1

private instance {P : Input n} {p : Fin n} : DecidableRel (polarLE P p) :=
  fun a b => inferInstanceAs (Decidable ((terrainPoint P p a).1 ≤ (terrainPoint P p b).1))

private instance {P : Input n} {p : Fin n} : IsTrans _ (polarLE P p) :=
  ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩

private instance {P : Input n} {p : Fin n} : Std.Total (polarLE P p) :=
  ⟨fun _ _ => le_total _ _⟩

private theorem polarLE_antisymm (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    Std.Antisymm (polarLE P p) :=
  ⟨fun _ _ h₁ h₂ => terrainSlope_injective hGP (le_antisymm h₁ h₂)⟩

private def polarSort (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (s : Finset (RightVertex P p)) : List (RightVertex P p) :=
  letI := polarLE_antisymm P p hGP
  s.sort (polarLE P p)

private theorem polarSort_angular (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (s : Finset (RightVertex P p)) : Angular (polarSort P p hGP s) := by
  letI := polarLE_antisymm P p hGP
  change Angular (s.sort (polarLE P p))
  exact (List.pairwise_and_iff.mpr ⟨s.pairwise_sort (polarLE P p), s.sort_nodup (polarLE P p)⟩).imp
    (fun h => lt_of_le_of_ne h.1 (fun he => h.2 (terrainSlope_injective hGP he)))

private theorem polarSort_self {P : Input n} {p : Fin n} (hGP : GeneralPosition P)
    {qs : List (RightVertex P p)} (h : Angular qs) :
    polarSort P p hGP qs.toFinset = qs := by
  letI := polarLE_antisymm P p hGP
  have hn : qs.Nodup := h.imp (fun hlt he => hlt.ne (congrArg (fun i : RightVertex P p =>
    (terrainPoint P p i).1) he))
  exact (List.toFinset_sort (polarLE P p) hn).mpr (h.imp (fun hlt => hlt.le))

private def accept {P : Input n} {p : Fin n} (qs : List (RightVertex P p)) :
    Option (List (Fin n)) := by
  classical
  exact if 2 ≤ qs.length ∧ TerrainClique qs then some (p :: indices qs) else none

private def candidatesAt (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :
    List (List (Fin n)) :=
  (Finset.univ : Finset (RightVertex P p)).powerset.toList.filterMap
    (fun s => accept (polarSort P p hGP s))

def candidates (P : Input n) (hGP : GeneralPosition P) : List (List (Fin n)) :=
  (List.finRange n).flatMap (candidatesAt P hGP)

private theorem sound_candidate {P : Input n} {hGP : GeneralPosition P} {vs : List (Fin n)}
    (h : vs ∈ candidates P hGP) :
    vs.Nodup ∧ CCW P vs ∧ InEmptyConvexPosition P vs.toFinset := by
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp h
  obtain ⟨s, _, hs⟩ := List.mem_filterMap.mp hp
  let qs := polarSort P p hGP s
  have hAng := polarSort_angular P p hGP s
  change accept qs = some vs at hs
  by_cases hh : 2 ≤ qs.length ∧ TerrainClique qs
  · have hList : p :: indices qs = vs := by simpa [accept, hh] using hs
    obtain ⟨hOrder, hEmpty⟩ := (emptyAnchoredPolygon_iff_clique hGP hAng hh.1).mpr hh.2
    exact hList ▸ ⟨anchored_nodup_of_angular hAng, hOrder, hEmpty⟩
  · simp [accept, hh] at hs

private theorem complete_candidate {P : Input n}
    (hx : Function.Injective fun i => (P.pt i).1) {hGP : GeneralPosition P}
    {s : Finset (Fin n)} (hEmpty : InEmptyConvexPosition P s) (hLen : 3 ≤ s.card) :
    ∃ vs ∈ candidates P hGP, vs.toFinset = s ∧ vs.length = s.card := by
  obtain ⟨p, qs, hClique, hSize, hSet, hLen⟩ := empty_subset_clique P hx hGP s hEmpty hLen
  refine ⟨p :: indices qs, List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩, hSet, hLen⟩
  apply List.mem_filterMap.mpr
  refine ⟨qs.toFinset, by simp, ?_⟩
  rw [polarSort_self hGP (clique_angular hClique)]
  simp [accept, hSize, hClique]

/-- Any set contained in one line has an empty planar interior after convexification. -/
theorem interior_hull_empty_of_line {a b : Point} (hab : a ≠ b) {S : Set Point}
    (hLine : ∀ z ∈ S, orient a b z = 0) : interior (convexHull ℝ S) = ∅ := by
  let c : Point := (a.1 - (b.2 - a.2), a.2 + (b.1 - a.1))
  have hOri : orient a b c = (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    simp only [orient, c]
    ring
  have hPos : 0 < orient a b c := by
    rw [hOri]
    by_cases hX : b.1 = a.1
    · have hY : b.2 ≠ a.2 := fun hy => hab (Prod.ext hX.symm hy.symm)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hY))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hX)) (sq_nonneg _)
  have h₁ : convexHull ℝ S ⊆ {z | 0 ≤ orient a b z} :=
    convexHull_min (fun z hz => (hLine z hz).ge) (convex_orient_halfplane a b)
  have h₂ : convexHull ℝ S ⊆ {z | 0 ≤ orient b a z} :=
    convexHull_min (fun z hz => by simpa only [Set.mem_setOf_eq, orient_swap b a z, hLine z hz,
      neg_zero] using (le_rfl : (0 : ℝ) ≤ 0)) (convex_orient_halfplane b a)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hPosZ := interior_side_pos hPos (interior_mono h₁ hz)
  have hNegZ : 0 ≤ orient b a z := h₂ (interior_subset hz)
  rw [orient_swap b a z] at hNegZ
  exact hPosZ.not_ge (neg_nonneg.mp hNegZ)

theorem empty_hull_short (P : Input n) (vs : List (Fin n))
    (hn : vs.Nodup) (hl : vs.length ≤ 2) : IsEmptyHull P vs.toFinset := by
  cases vs with
  | nil => simp [IsEmptyHull, pts]
  | cons a rest =>
    cases rest with
    | nil =>
      let b : Point := ((P.pt a).1 + 1, (P.pt a).2)
      have hab : P.pt a ≠ b := by
        intro he
        have hx : (P.pt a).1 = (P.pt a).1 + 1 := congrArg Prod.fst he
        linarith
      have hHull := interior_hull_empty_of_line hab (S := pts P [a].toFinset) (fun z hz => by
        have he : z = P.pt a := by simpa [pts] using hz
        subst z
        simp [orient])
      intro z
      rw [hHull]
      exact Set.notMem_empty _
    | cons b rest =>
      cases rest with
      | nil =>
        have hneq : a ≠ b := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
        have hab : P.pt a ≠ P.pt b := fun he => hneq (P.distinct he)
        have hHull := interior_hull_empty_of_line hab (S := pts P [a, b].toFinset) (fun z hz => by
          have he : z = P.pt a ∨ z = P.pt b := by simpa [pts, Set.image_insert_eq] using hz
          rcases he with rfl | rfl <;> simp [orient, mul_comm])
        intro z
        rw [hHull]
        exact Set.notMem_empty _
      | cons c rest => simp at hl

private def longest (base : List (Fin n)) : List (List (Fin n)) → List (Fin n)
  | [] => base
  | a :: as =>
    let best := longest base as
    if a.length ≤ best.length then best else a

private theorem longest_spec (base : List (Fin n)) (cs : List (List (Fin n))) :
    longest base cs ∈ base :: cs ∧ ∀ x ∈ base :: cs, x.length ≤ (longest base cs).length := by
  induction cs with
  | nil => simp [longest]
  | cons a as ih =>
    obtain ⟨hIn, hMax⟩ := ih
    by_cases h : a.length ≤ (longest base as).length
    · simp only [longest, ite_eq_left h]
      have hIn' : longest base as ∈ base :: a :: as := by
        rcases List.mem_cons.mp hIn with hBase | hAs
        · exact List.mem_cons.mpr (Or.inl hBase)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons_of_mem _ hAs))
      refine ⟨hIn', fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hMax x (List.mem_cons_self ..)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact hMax x (List.mem_cons_of_mem _ hx)
    · simp only [longest, ite_eq_right h]
      have ha : (longest base as).length ≤ a.length := le_of_not_ge h
      refine ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hMax x (List.mem_cons_self ..)).trans ha
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact (hMax x (List.mem_cons_of_mem _ hx)).trans ha

/-- The exact empty-case baseline evaluates every anchored terrain subset and
    chooses a maximum-length accepted word, including the small-input fallback. -/
def solve (P : Input n) (hGP : GeneralPosition P) : List (Fin n) :=
  longest ((List.finRange n).take 2) (candidates (sheared P) ((generalPosition_sheared_iff P).mpr hGP))

theorem solve_optimal (P : Input n) (hGP : GeneralPosition P) : EmptyOptimal P (solve P hGP) := by
  let base := (List.finRange n).take 2
  let Q := sheared P
  let hGQ := (generalPosition_sheared_iff P).mpr hGP
  let cs := candidates Q hGQ
  obtain ⟨hMem, hMax⟩ := longest_spec base cs
  change EmptyOptimal P (longest base cs)
  have hBaseLen : base.length = min 2 n := by simp [base]
  have hValid : (longest base cs).Nodup ∧ CCW P (longest base cs) ∧
      InEmptyConvexPosition P (longest base cs).toFinset := by
    rcases List.mem_cons.mp hMem with hSmall | hCandidate
    · rw [hSmall]
      have hn : base.Nodup := (List.nodup_finRange n).sublist (List.take_sublist ..)
      have hl : base.length ≤ 2 := hBaseLen ▸ Nat.min_le_left 2 n
      exact ⟨hn, Solve.short_order P base hl, Solve.short_position P base hn hl, empty_hull_short P base hn hl⟩
    · obtain ⟨hn, hOrder, hEmpty⟩ := sound_candidate hCandidate
      exact ⟨hn, (ccw_sheared_iff P _).mp hOrder, (emptyPosition_sheared_iff P _).mp hEmpty⟩
  refine ⟨hValid.1, hValid.2.1, hValid.2.2, fun s hs => ?_⟩
  by_cases hSmall : s.card ≤ 2
  · have hn : s.card ≤ n := by simpa using s.card_le_univ
    have hsLen : s.card ≤ base.length := by rw [hBaseLen]; exact Nat.le_min.mpr ⟨hSmall, hn⟩
    exact hsLen.trans (hMax base (List.mem_cons_self ..))
  · obtain ⟨vs, hv, _, hvLen⟩ := complete_candidate (hGP := hGQ) (sheared_x_injective P)
      ((emptyPosition_sheared_iff P s).mpr hs) (by omega)
    exact hvLen ▸ hMax vs (List.mem_cons_of_mem _ hv)

end ConvexLean.EmptySolve

