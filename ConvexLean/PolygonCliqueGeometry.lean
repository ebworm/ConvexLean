import ConvexLean.PolygonBlockers
import ConvexLean.EmptyQuadIncidence
import ConvexLean.ProjectionPolygon
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A visible clique on polygon boundary vertices has an empty convex hull
contained in the polygon. -/

noncomputable section

namespace ConvexLean.PolygonVisibility

open Projection (GeneralPosition triangle)
open scoped Classical

variable {n : Nat}

def VisibleClique (R : Set Point) (P : Input n) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, Sees R (P.pt a) (P.pt b)

theorem caratheodory_planar {S : Set Point} {z : Point} (hz : z ∈ convexHull ℝ S) :
    (∃ a ∈ S, z = a) ∨
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ z ∈ segment ℝ a b) ∨
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ z ∈ triangle a b c := by
  rw [convexHull_eq_union] at hz
  simp only [Set.mem_iUnion, exists_prop] at hz
  obtain ⟨t, htS, htIndependent, hz⟩ := hz
  have hCard : t.card ≤ 3 := by
    rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    let i : t := ⟨a, ha⟩
    have hLI := (affineIndependent_iff_linearIndependent_vsub ℝ (fun x : t => (x : Point)) i).mp htIndependent
    have hNum := hLI.fintype_card_le_finrank
    have hCount : Fintype.card {j : t // j ≠ i} = t.card - 1 := by
      rw [Fintype.card_subtype_compl (fun j : t => j = i), Fintype.card_subtype_eq]
      simp
    rw [hCount] at hNum
    have hDim : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
    rw [hDim] at hNum
    omega
  have hCases : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hCases with hc | hc | hc | hc
  · have he := Finset.card_eq_zero.mp hc
    simp [he] at hz
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    have ha : a ∈ S := htS (by simp)
    have he : z = a := by simpa [convexHull_singleton] using hz
    exact Or.inl ⟨a, ha, he⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ht : (↑({a, b} : Finset Point) : Set Point) = {a, b} := by simp
    rw [ht, convexHull_pair] at hz
    exact Or.inr (Or.inl ⟨a, htS (by simp), b, htS (by simp), hab, hz⟩)
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
    have ht : (↑({a, b, c} : Finset Point) : Set Point) = {a, b, c} := by simp
    rw [ht] at hz
    exact Or.inr (Or.inr ⟨a, htS (by simp), b, htS (by simp), c, htS (by simp), hab, hac, hbc, hz⟩)

private theorem sees_points {P : Input n} {R : Set Point} {s : Finset (Fin n)}
    (hC : VisibleClique R P s) {a b : Point} (ha : a ∈ pts P s) (hb : b ∈ pts P s) : Sees R a b := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  exact hC i hi j hj

private theorem points_not_collinear {P : Input n} (hGP : GeneralPosition P) {s : Finset (Fin n)}
    {a b c : Point} (ha : a ∈ pts P s) (hb : b ∈ pts P s) (hc : c ∈ pts P s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : orient a b c ≠ 0 := by
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨j, _, rfl⟩ := hb
  obtain ⟨k, _, rfl⟩ := hc
  exact hGP i j k (fun he => hab (congrArg P.pt he)) (fun he => hac (congrArg P.pt he))
    (fun he => hbc (congrArg P.pt he))

private theorem triangle_flip (a b c : Point) : triangle a b c = triangle b a c := by
  unfold triangle
  congr 1
  ext z
  simp [or_left_comm]

theorem clique_hull_contained {P : Input n} {R : Set Point} {s : Finset (Fin n)}
    (hGP : GeneralPosition P) (hConnected : IsPreconnected Rᶜ)
    (hOutside : ∃ z, z ∉ R ∧ z ∉ convexHull ℝ (pts P s)) (hC : VisibleClique R P s) :
    convexHull ℝ (pts P s) ⊆ R := by
  obtain ⟨outside, hout, hHull⟩ := hOutside
  intro z hz
  rcases caratheodory_planar hz with ⟨a, ha, he⟩ | ⟨a, ha, b, hb, _, hz⟩ | ⟨a, ha, b, hb, c, hc, hn₁, hn₂, hn₃, hz⟩
  · rw [he]
    exact sees_points hC ha ha (left_mem_segment ℝ a a)
  · exact sees_points hC ha hb hz
  · have hSub : triangle a b c ⊆ convexHull ℝ (pts P s) := by
      refine convexHull_mono ?_
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hNe := points_not_collinear hGP ha hb hc hn₁ hn₂ hn₃
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · have hPos : 0 < orient b a c := by rw [orient_swap]; exact neg_pos.mpr hLt
      have hNot : outside ∉ triangle b a c := by rw [← triangle_flip a b c]; exact fun he => hHull (hSub he)
      apply visible_triangle hPos hConnected ⟨outside, hout, hNot⟩
        (sees_points hC hb ha) (sees_points hC ha hc) (sees_points hC hc hb)
      rw [← triangle_flip a b c]
      exact hz
    · exact visible_triangle hGt hConnected ⟨outside, hout, fun he => hHull (hSub he)⟩
        (sees_points hC ha hb) (sees_points hC hb hc) (sees_points hC hc ha) hz

theorem clique_hull_empty {P : Input n} {R : Set Point} {s : Finset (Fin n)} (hFrontier : ∀ v, P.pt v ∈ frontier R)
    (hInside : convexHull ℝ (pts P s) ⊆ R) : IsEmptyHull P s := by
  intro z hz
  have h := interior_mono hInside hz
  exact ((mem_frontier_iff_notMem_interior (interior_subset h)).mp (hFrontier z)) h

theorem segment_collinear {a b z : Point} (hz : z ∈ segment ℝ a b) : orient a b z = 0 := by
  obtain ⟨r, s, _, _, hSum, rfl⟩ := hz
  unfold orient
  change (b.1 - a.1) * (r * a.2 + s * b.2 - a.2) -
      (b.2 - a.2) * (r * a.1 + s * b.1 - a.1) = 0
  linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * hSum

theorem clique_hull_convex_position {P : Input n} {R : Set Point} {s : Finset (Fin n)}
    (hGP : GeneralPosition P) (hFrontier : ∀ v, P.pt v ∈ frontier R)
    (hInside : convexHull ℝ (pts P s) ⊆ R) : InConvexPosition (pts P s) := by
  apply (position_iff (pts P s)).mpr
  rintro _ ⟨q, hq, rfl⟩ hIn
  have hFresh {u : Point} (h : u ∈ pts P s \ {P.pt q}) : u ≠ P.pt q :=
    fun e => h.2 (Set.mem_singleton_iff.mpr e)
  rcases caratheodory_planar hIn with ⟨a, ha, he⟩ | ⟨a, ha, b, hb, hab, hm⟩ |
    ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hm⟩
  · exact hFresh ha he.symm
  · have hN := points_not_collinear hGP ha.1 hb.1 (show P.pt q ∈ pts P s from ⟨q, hq, rfl⟩)
      hab (hFresh ha) (hFresh hb)
    exact hN (segment_collinear hm)
  · obtain ⟨a', ha', rfl⟩ := ha.1
    obtain ⟨b', hb', rfl⟩ := hb.1
    obtain ⟨c', hc', rfl⟩ := hc.1
    have hTriangle {u v w : Fin n} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
        triangle (P.pt u) (P.pt v) (P.pt w) ⊆ R := by
      refine (convexHull_mono ?_).trans hInside
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, rfl⟩
      · exact ⟨w, hw, rfl⟩
    have hExclude {u v w : Fin n} (hPos : 0 < orient (P.pt u) (P.pt v) (P.pt w))
        (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (hqU : P.pt u ≠ P.pt q)
        (hqV : P.pt v ≠ P.pt q) (hqW : P.pt w ≠ P.pt q)
        (hqMem : P.pt q ∈ triangle (P.pt u) (P.pt v) (P.pt w)) : False := by
      have hEmpty : Projection.EmptyTriangle P u v w :=
        fun z => boundary_vertex_not_in_triangle (hTriangle hu hv hw) (hFrontier z)
      rcases EmptyQuadIncidence.empty_triangle_only_vertices hGP hPos hEmpty hqMem with he | he | he
      · exact hqU (congrArg P.pt he.symm)
      · exact hqV (congrArg P.pt he.symm)
      · exact hqW (congrArg P.pt he.symm)
    have hN := hGP a' b' c' (fun he => hab (congrArg P.pt he))
      (fun he => hac (congrArg P.pt he)) (fun he => hbc (congrArg P.pt he))
    rcases lt_or_gt_of_ne hN with hLt | hGt
    · have hPos : 0 < orient (P.pt b') (P.pt a') (P.pt c') := by rw [orient_swap]; exact neg_pos.mpr hLt
      rw [triangle_flip] at hm
      exact hExclude hPos hb' ha' hc' (hFresh hb) (hFresh ha) (hFresh hc) hm
    · exact hExclude hGt ha' hb' hc' (hFresh ha) (hFresh hb) (hFresh hc) hm

theorem clique_iff_empty_convex_contained {P : Input n} {R : Set Point} {s : Finset (Fin n)}
    (hGP : GeneralPosition P) (hFrontier : ∀ v, P.pt v ∈ frontier R) (hConnected : IsPreconnected Rᶜ)
    (hOutside : ∃ z, z ∉ R ∧ z ∉ convexHull ℝ (pts P s)) :
    VisibleClique R P s ↔ InEmptyConvexPosition P s ∧ convexHull ℝ (pts P s) ⊆ R := by
  constructor
  · intro hC
    have hInside := clique_hull_contained hGP hConnected hOutside hC
    exact ⟨⟨clique_hull_convex_position hGP hFrontier hInside, clique_hull_empty hFrontier hInside⟩, hInside⟩
  · rintro ⟨_, hInside⟩ i hi j hj z hz
    have hi' : P.pt i ∈ pts P s := ⟨i, hi, rfl⟩
    have hj' : P.pt j ∈ pts P s := ⟨j, hj, rfl⟩
    exact hInside (segment_subset_convexHull hi' hj' hz)

theorem compact_clique_iff_empty_convex_contained {P : Input n} {R : Set Point} {s : Finset (Fin n)}
    (hGP : GeneralPosition P) (hFrontier : ∀ v, P.pt v ∈ frontier R)
    (hCompact : IsCompact R) (hConnected : IsPreconnected Rᶜ) :
    VisibleClique R P s ↔ InEmptyConvexPosition P s ∧ convexHull ℝ (pts P s) ⊆ R := by
  apply clique_iff_empty_convex_contained hGP hFrontier hConnected
  let K := R ∪ convexHull ℝ (pts P s)
  have hK : IsCompact K := hCompact.union (((Finset.finite_toSet s).image P.pt).isCompact_convexHull ℝ)
  rcases K.eq_empty_or_nonempty with hEmpty | hSome
  · have h : ((0, 0) : Point) ∉ K := by rw [hEmpty]; simp
    exact ⟨(0, 0), fun hz => h (Or.inl hz), fun hz => h (Or.inr hz)⟩
  · obtain ⟨z, _, hMax⟩ := hK.exists_isMaxOn hSome continuous_fst.continuousOn
    let w : Point := (z.1 + 1, 0)
    have h : w ∉ K := by
      intro hw
      have hp := isMaxOn_iff.mp hMax w hw
      change z.1 + 1 ≤ z.1 at hp
      linarith
    exact ⟨w, fun hz => h (Or.inl hz), fun hz => h (Or.inr hz)⟩

end ConvexLean.PolygonVisibility
