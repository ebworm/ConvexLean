import ConvexLean.Turns

/-! The walk-length bound used by the two-copy test in Section 8.4. -/

namespace ConvexLean

open Scan (Edge Path flipEdge)
open Directions (Rightward Leftward edgeSlope directionLT)

variable {n : ℕ}

/-- An upper bound on the number of vertices of either kind of strict chain. -/
def ChainBound (P : Input n) (U : ℕ) : Prop :=
  ∀ vs, XSorted P vs → CCW P vs ∨ CW P vs → vs.length ≤ U

theorem directed_path_length_add_two_le (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    {U : ℕ} (hU : ChainBound P U) {p q : Fin n} {es : List (Edge (Fin n))}
    (hPath : Path p q es) (hOrd : es.Pairwise (directionLT P))
    (hNoLoop : ∀ e ∈ es, e.1 ≠ e.2) : es.length + 2 ≤ 2 * U := by
  obtain ⟨rs, ls, rfl, hRight, hLeft⟩ := Directions.split_edges hx hOrd hNoLoop
  obtain ⟨m, hR, hL⟩ := Scan.Path.append_iff.mp hPath
  obtain ⟨hOrdR, hOrdL, _⟩ := List.pairwise_append.mp hOrd
  have hSlopeR := Directions.ordered_edges_slope_mono hOrdR
    (fun e he => Directions.half_eq_zero.mpr (hRight e he))
  have hSlopeL := Directions.ordered_edges_slope_mono hOrdL
    (fun e he => Directions.half_eq_one.mpr (hLeft e he).not_gt)
  have hTrailR := (path_trail hR).1
  have hXr : XSorted P (p :: rs.map Prod.snd) := trail_xSorted (hTrailR.symm ▸ hRight)
  have hCr : CCW P (p :: rs.map Prod.snd) := ccw_of_trail hXr (hTrailR.symm ▸ hSlopeR)
  have hr := hU _ hXr (Or.inl hCr)
  let flipped := ls.reverse.map flipEdge
  have hPr : Path q m flipped := hL.flip_reverse
  have hFlip : ∀ e ∈ flipped, Rightward P e := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact hLeft f (List.mem_reverse.mp hf)
  have hFlipSlope : flipped.Pairwise (fun a b => edgeSlope P b < edgeSlope P a) :=
    Directions.slope_decreasing_flip_reverse hSlopeL
  have hTrailL := (path_trail hPr).1
  have hXl : XSorted P (q :: flipped.map Prod.snd) := trail_xSorted (hTrailL.symm ▸ hFlip)
  have hCl : CW P (q :: flipped.map Prod.snd) := cw_of_decreasing_trail hXl (hTrailL.symm ▸ hFlipSlope)
  have hl := hU _ hXl (Or.inr hCl)
  simp only [flipped, List.length_cons, List.length_map, List.length_reverse, List.length_append] at hr hl ⊢
  omega

theorem sweep_walk_length_add_two_le (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    {U : ℕ} (hU : ChainBound P U) {p q : Fin n} {es : List (Edge (Fin n))}
    (h : Scan.Walk p (Directions.schedule P) q es) : es.length + 2 ≤ 2 * U := by
  obtain ⟨⟨hOrd, hNoLoop⟩, hPath⟩ := Directions.schedule_walk_iff.mp h
  exact directed_path_length_add_two_le P hx hU hPath hOrd hNoLoop

theorem sweep_walk_length_le (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    {U : ℕ} (hU : ChainBound P U) {p q : Fin n} {es : List (Edge (Fin n))}
    (h : Scan.Walk p (Directions.schedule P) q es) : es.length ≤ 2 * U := by
  have hlen := sweep_walk_length_add_two_le P hx hU h
  omega

/-- Two copies of the initial schedule allow at most four monotone chains. -/
theorem two_copy_walk_length_le (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    {U : ℕ} (hU : ChainBound P U) {p m q : Fin n} {first second : List (Edge (Fin n))}
    (hFirst : Scan.Walk p (Directions.schedule P) m first)
    (hSecond : Scan.Walk m (Directions.schedule P) q second) : (first ++ second).length ≤ 4 * U := by
  have ha := sweep_walk_length_le P hx hU hFirst
  have hb := sweep_walk_length_le P hx hU hSecond
  rw [List.length_append]
  omega

theorem two_copy_walk_length_lt (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    {U : ℕ} (hU : ChainBound P U) {p m q : Fin n} {first second : List (Edge (Fin n))}
    (hFirst : Scan.Walk p (Directions.schedule P) m first)
    (hSecond : Scan.Walk m (Directions.schedule P) q second) : (first ++ second).length < 4 * U := by
  have ha := sweep_walk_length_add_two_le P hx hU hFirst
  have hb := sweep_walk_length_add_two_le P hx hU hSecond
  rw [List.length_append]
  omega

end ConvexLean
