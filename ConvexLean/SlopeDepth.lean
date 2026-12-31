import ConvexLean.PackingPerturbation
import ConvexLean.CrossingCharges

/-! Simultaneous admissibility of a slope at internal occurrences of a vertex. -/

namespace ConvexLean.CrossingBound

open ChainReplacement (Increasing)
open Directions (edgeSlope)

variable {n : ℕ} {P : Input n}

def GapMidpoint (S : Finset ℝ) (t : ℝ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (∀ c ∈ S, ¬ (a < c ∧ c < b)) ∧ t = (a + b) / 2

theorem gap_midpoint_between (S : Finset ℝ) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ∃ t, GapMidpoint S t ∧ a < t ∧ t < b := by
  classical
  let candidates := S.filter fun c => a < c
  obtain ⟨c, hc, hMin⟩ := candidates.exists_min_image id ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
  have hm := Finset.mem_filter.mp hc
  have hcb := hMin b (Finset.mem_filter.mpr ⟨hb, hab⟩)
  refine ⟨(a + c) / 2, ⟨a, ha, c, hm.1, hm.2, ?_, rfl⟩, by linarith [hm.2], by dsimp at hcb; linarith [hm.2]⟩
  intro d hd hd'
  exact hd'.2.not_ge (hMin d (Finset.mem_filter.mpr ⟨hd, hd'.1⟩))

theorem common_open_interval {I : Type*} {s : Finset I} (hs : s.Nonempty) (lo hi : I → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, lo i < hi j) : ∃ t : ℝ, ∀ i ∈ s, lo i < t ∧ t < hi i := by
  obtain ⟨a, ha, hMax⟩ := s.exists_max_image lo hs
  obtain ⟨b, hb, hMin⟩ := s.exists_min_image hi hs
  have hgap := h a ha b hb
  refine ⟨(lo a + hi b) / 2, fun i hi' => ⟨(hMax i hi').trans_lt (by linarith), (by linarith : _ < hi b).trans_le (hMin i hi')⟩⟩

theorem common_gap_midpoint {I : Type*} {s : Finset I} (hs : s.Nonempty) (S : Finset ℝ) (lo hi : I → ℝ)
    (hEndpoints : ∀ i ∈ s, lo i ∈ S ∧ hi i ∈ S) (h : ∀ i ∈ s, ∀ j ∈ s, lo i < hi j) :
    ∃ t : ℝ, GapMidpoint S t ∧ ∀ i ∈ s, lo i < t ∧ t < hi i := by
  obtain ⟨a, ha, hMax⟩ := s.exists_max_image lo hs
  obtain ⟨b, hb, hMin⟩ := s.exists_min_image hi hs
  obtain ⟨t, ht, hL, hR⟩ := gap_midpoint_between S (hEndpoints a ha).1 (hEndpoints b hb).2 (h a ha b hb)
  exact ⟨t, ht, fun i hi' => ⟨(hMax i hi').trans_lt hL, hR.trans_le (hMin i hi')⟩⟩

/-- A set of occurrences covering one perturbed slope also shares an original
slope. The chosen original slope lies strictly inside every interval. -/
theorem original_incident_depth {I : Type*} {s : Finset I} (hs : s.Nonempty) {p : Fin n}
    (u v : I → Fin n) (hx : Function.Injective fun i => (P.pt i).1) {ε : ℝ} (he : 0 < ε)
    (hStrict : ∀ e f : Edge n, e.1 ≠ e.2 → f.1 ≠ f.2 →
      edgeSlope P e < edgeSlope P f → edgeSlope (perturb P hx ε) e < edgeSlope (perturb P hx ε) f)
    (hX : ∀ i ∈ s, (P.pt (u i)).1 < (P.pt p).1 ∧ (P.pt p).1 < (P.pt (v i)).1)
    {t : ℝ} (hMeet : ∀ i ∈ s, edgeSlope (perturb P hx ε) (u i, p) < t ∧
      t < edgeSlope (perturb P hx ε) (p, v i)) :
    ∃ t' : ℝ, ∀ i ∈ s, edgeSlope P (u i, p) < t' ∧ t' < edgeSlope P (p, v i) := by
  apply common_open_interval hs (fun i => edgeSlope P (u i, p)) (fun i => edgeSlope P (p, v i))
  intro i hi j hj
  by_contra! hn
  have ht := disjoint_incident_intervals_preserved P hx he hStrict (hX i hi).1 (hX j hj).2 hn
  exact lt_asymm ht ((hMeet i hi).1.trans (hMeet j hj).2)

theorem support_strict_at_other {S : Finset (Fin n)} {p q v : Fin n}
    (hGP : Projection.GeneralPosition P) (hpq : (P.pt p).1 < (P.pt q).1)
    (hSup : SupportsBelow P S p q) (hv : v ∈ S) (hnp : p ≠ v) (hnq : q ≠ v) :
    height (P.pt p) (P.pt q) (P.pt v).1 < (P.pt v).2 := by
  apply (hSup v hv).lt_of_ne
  intro hEq
  have hpq' : p ≠ q := fun h => hpq.ne (congrArg (fun i => (P.pt i).1) h)
  apply hGP p q v hpq' hnp hnq
  rw [orient_eq_height hpq.ne', hEq, sub_self, mul_zero]

theorem charge_hits_incident {A B : Finset (Fin n)} {e f : Edge n} {p q u v : Fin n}
    (hGP : Projection.GeneralPosition P) (h : Charge P A B e f p q) (huA : u ∈ A) (hvA : v ∈ A)
    (hu : (P.pt u).1 < (P.pt p).1) (hv : (P.pt p).1 < (P.pt v).1) :
    edgeSlope P (u, p) < slope (P.pt p) (P.pt q) ∧ slope (P.pt p) (P.pt q) < edgeSlope P (p, v) := by
  obtain ⟨x, hpx, hxq, _⟩ := h.meet
  have hpq := hpx.trans hxq
  have hpu : p ≠ u := fun h' => hu.ne (congrArg (fun i => (P.pt i).1) h'.symm)
  have hpv : p ≠ v := fun h' => hv.ne (congrArg (fun i => (P.pt i).1) h')
  have hqu : q ≠ u := fun h' => h.q_not_left (h'.symm ▸ huA)
  have hqv : q ≠ v := fun h' => h.q_not_left (h'.symm ▸ hvA)
  have hU := support_strict_at_other hGP hpq h.support (Finset.mem_union_left _ huA) hpu hqu
  have hV := support_strict_at_other hGP hpq h.support (Finset.mem_union_left _ hvA) hpv hqv
  have hSlopeU := slope_mul_dx (a := P.pt u) (b := P.pt p) hu.ne'
  have hSlopeV := slope_mul_dx (a := P.pt p) (b := P.pt v) hv.ne'
  unfold height at hU hV
  constructor
  · apply (mul_lt_mul_iff_of_pos_right (sub_pos.mpr hu)).mp
    change slope (P.pt u) (P.pt p) * ((P.pt p).1 - (P.pt u).1) < _
    linarith only [hU, hSlopeU]
  · apply (mul_lt_mul_iff_of_pos_right (sub_pos.mpr hv)).mp
    change _ < slope (P.pt p) (P.pt v) * ((P.pt v).1 - (P.pt p).1)
    linarith only [hV, hSlopeV]

end ConvexLean.CrossingBound
