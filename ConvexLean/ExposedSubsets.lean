import ConvexLean.FastOrdinary
import ConvexLean.Boundary

/-! Convex position and strict linear exposure, including inputs with collinearities. -/
namespace ConvexLean.ExposedSubsets

noncomputable section

variable {n : ℕ} {P : Input n}

def score (u x : Point) : ℝ := u.1 * x.1 + u.2 * x.2

def Exposes (P : Input n) (S : Finset (Fin n)) (p : Fin n) (u : Point) : Prop :=
  ∀ q ∈ S, q ≠ p → score u (P.pt q) < score u (P.pt p)

def AllExposed (P : Input n) (S : Finset (Fin n)) : Prop := ∀ p ∈ S, ∃ u, Exposes P S p u

theorem position_of_exposed {S : Finset (Fin n)} (h : AllExposed P S) : InConvexPosition (pts P S) := by
  apply (position_iff _).mpr
  rintro _ ⟨p, hp, rfl⟩ hIn
  obtain ⟨u, hu⟩ := h p hp
  let below := {x | score u x < score u (P.pt p)}
  have hConvex : Convex ℝ below := by
    intro a ha b hb r s hr hs hSum
    change score u a < score u (P.pt p) at ha
    change score u b < score u (P.pt p) at hb
    change score u (r • a + s • b) < score u (P.pt p)
    have hEval : score u (r • a + s • b) = r * score u a + s * score u b := by
      unfold score
      change u.1 * (r * a.1 + s * b.1) + u.2 * (r * a.2 + s * b.2) = _
      ring
    rw [hEval]
    rcases hr.eq_or_lt with he | hPos
    · have hsOne : s = 1 := by linarith
      simpa [← he, hsOne] using hb
    · calc
        _ < r * score u (P.pt p) + s * score u (P.pt p) :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha hPos) (mul_le_mul_of_nonneg_left hb.le hs)
        _ = _ := by rw [← add_mul, hSum, one_mul]
  have hBelow : pts P S \ {P.pt p} ⊆ below := by
    rintro _ ⟨⟨q, hq, rfl⟩, hne⟩
    exact hu q hq (fun he => hne (by simp [he]))
  have hContradiction := convexHull_min hBelow hConvex hIn
  change score u (P.pt p) < score u (P.pt p) at hContradiction
  exact (lt_irrefl _) hContradiction

def rightNormal (a b : Point) : Point := (b.2 - a.2, a.1 - b.1)

theorem normal_score_sub (a b x y : Point) :
    score (rightNormal a b) x - score (rightNormal a b) y = orient a b y - orient a b x := by
  unfold score rightNormal orient
  ring

theorem exposes_middle {a p b : Fin n} {tail : List (Fin n)} (h : CCW P (a :: p :: b :: tail)) :
    Exposes P (a :: p :: b :: tail).toFinset p (rightNormal (P.pt a) (P.pt b)) := by
  have hp : orient (P.pt a) (P.pt b) (P.pt p) < 0 := by
    rw [orient_swap_last]
    exact neg_lt_zero.mpr (h a p b (((List.nil_sublist tail).cons_cons b).cons_cons p |>.cons_cons a))
  intro q hq hNe
  rw [← sub_pos, normal_score_sub]
  have hBase : 0 ≤ orient (P.pt a) (P.pt b) (P.pt q) := by
    rw [List.mem_toFinset] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [orient]
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hNe rfl).elim
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [orient, mul_comm]
    · exact (h a b q (((List.singleton_sublist.mpr hq).cons_cons b).cons p |>.cons_cons a)).le
  exact sub_pos.mpr (hp.trans_le hBase)

theorem exposes_pair {a b : Fin n} (hab : a ≠ b) : Exposes P [a, b].toFinset a (P.pt a - P.pt b) := by
  intro q hq hNe
  simp only [List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hq
  have hqB := hq.resolve_left hNe
  subst q
  have hDistinct : P.pt a ≠ P.pt b := fun he => hab (P.distinct he)
  have he : score (P.pt a - P.pt b) (P.pt a) - score (P.pt a - P.pt b) (P.pt b) =
      ((P.pt a).1 - (P.pt b).1) ^ 2 + ((P.pt a).2 - (P.pt b).2) ^ 2 := by
    unfold score
    change ((P.pt a).1 - (P.pt b).1) * (P.pt a).1 + ((P.pt a).2 - (P.pt b).2) * (P.pt a).2 -
      (((P.pt a).1 - (P.pt b).1) * (P.pt b).1 + ((P.pt a).2 - (P.pt b).2) * (P.pt b).2) = _
    ring
  rw [← sub_pos, he]
  by_cases hx : (P.pt a).1 = (P.pt b).1
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr fun hy => hDistinct (Prod.ext hx hy)))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)

theorem exposes_head {p : Fin n} {tail : List (Fin n)} (h : CCW P (p :: tail))
    (hN : (p :: tail).Nodup) : ∃ u, Exposes P (p :: tail).toFinset p u := by
  cases tail using List.reverseRecOn with
  | nil =>
    refine ⟨(1, 0), ?_⟩
    intro q hq hNe
    exact (hNe (by simpa using hq)).elim
  | append_singleton tail a =>
    cases tail with
    | nil =>
      have hpa : p ≠ a := by simpa using (List.nodup_cons.mp hN).1
      exact ⟨P.pt p - P.pt a, exposes_pair hpa⟩
    | cons b rest =>
      have hRot := ccw_append_comm (l := p :: b :: rest) (r := [a]) h
      have hSet : (p :: ((b :: rest) ++ [a])).toFinset = (a :: p :: b :: rest).toFinset := by
        ext v
        simp [or_left_comm, or_comm, or_assoc]
      refine ⟨rightNormal (P.pt a) (P.pt b), ?_⟩
      rw [hSet]
      exact exposes_middle hRot

theorem exposed_of_ccw {vs : List (Fin n)} (h : CCW P vs) (hN : vs.Nodup) : AllExposed P vs.toFinset := by
  intro p hp
  rw [List.mem_toFinset] at hp
  obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp hp
  have hPerm : List.Perm ((p :: right) ++ left) (left ++ (p :: right)) := List.perm_append_comm
  obtain ⟨u, hu⟩ := exposes_head (ccw_append_comm h) (hPerm.nodup_iff.mpr hN)
  exact ⟨u, List.toFinset_eq_of_perm _ _ hPerm ▸ hu⟩

theorem run_maximum_exposed (P : Input n) (method : StartWindows.TestMethod) :
    let out := (FastOrdinary.run P method).out
    AllExposed P out.toFinset ∧ ∀ S, AllExposed P S → S.card ≤ out.length := by
  have h := FastOrdinary.run_optimal P method
  exact ⟨exposed_of_ccw h.order h.nodup, fun S hS => h.best S (position_of_exposed hS)⟩

end
end ConvexLean.ExposedSubsets
