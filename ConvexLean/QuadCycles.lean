import ConvexLean.QuadCycleGeometry
import ConvexLean.EmptyPolygonCount
import ConvexLean.SupportingEdges

/-! Empty quadrilateral cycles recorded by their two unordered opposite
pairs. The orientation and the split diagonal are forgotten. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Projection (GeneralPosition)
open scoped BigOperators
open scoped Classical

variable {n : Nat}

abbrev Gluing (n : Nat) := Σ _ : Fin n × Fin n, Fin n × Fin n

private def pair (a b : Fin n) : Finset (Fin n) := {a, b}

private theorem pair_comm (a b : Fin n) : pair a b = pair b a := by
  ext i
  simp [pair, or_comm]

private theorem pair_eq_cases {a b c d : Fin n} (hab : a ≠ b) (he : pair a b = pair c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by
    have hm : a ∈ pair a b := by simp [pair]
    rw [he] at hm
    simpa [pair] using hm
  have hb : b = c ∨ b = d := by
    have hm : b ∈ pair a b := by simp [pair]
    rw [he] at hm
    simpa [pair] using hm
  rcases ha with ha | ha
  · exact Or.inl ⟨ha, hb.resolve_left (fun hb => hab (ha.trans hb.symm))⟩
  · exact Or.inr ⟨ha, hb.resolve_right (fun hb => hab (ha.trans hb.symm))⟩

abbrev Cycle (n : Nat) := Finset (Finset (Fin n))

private def splitPair (g : Gluing n) : Finset (Fin n) := pair g.1.1 g.1.2

private def otherPair (g : Gluing n) : Finset (Fin n) := pair g.2.1 g.2.2

def cycleOf (g : Gluing n) : Cycle n := {splitPair g, otherPair g}

def cycleVertices (q : Cycle n) : Finset (Fin n) := q.biUnion id

@[simp] theorem cycleVertices_mk (a b c d : Fin n) :
    cycleVertices (cycleOf ⟨(a, b), (c, d)⟩) = {a, b, c, d} := by
  simp only [cycleVertices, cycleOf, Finset.biUnion_insert, Finset.singleton_biUnion,
    id_eq, splitPair, otherPair, pair]
  ext i
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem mem_gluings_iff {P : Input n} {g : Gluing n} :
    g ∈ gluings P ↔ (P.pt g.1.1).1 < (P.pt g.1.2).1 ∧
      Partner P true g.1.1 g.1.2 g.2.1 ∧ Partner P false g.1.1 g.1.2 g.2.2 := by
  simp [gluings, diagonals, Finset.mem_sigma, Finset.mem_product]

private theorem split_ne_other {P : Input n} {g : Gluing n} (hg : g ∈ gluings P) :
    splitPair g ≠ otherPair g := by
  obtain ⟨_, hc, hd⟩ := mem_gluings_iff.mp hg
  have h := glued_distinct hc hd
  intro he
  rcases pair_eq_cases h.ab he with he | he
  · exact h.ac he.1
  · exact h.ad he.1

private theorem split_eq_or_other {u v : Gluing n} (h : cycleOf u = cycleOf v) :
    splitPair u = splitPair v ∨ splitPair u = otherPair v := by
  have hm : splitPair u ∈ cycleOf u := by simp [cycleOf]
  rw [h] at hm
  simpa [cycleOf] using hm

private theorem other_eq_of_split_eq {P : Input n} {u v : Gluing n} (hu : u ∈ gluings P)
    (h : cycleOf u = cycleOf v) (he : splitPair u = splitPair v) : otherPair u = otherPair v := by
  have hm : otherPair u ∈ cycleOf u := by simp [cycleOf]
  rw [h] at hm
  rcases (show otherPair u = splitPair v ∨ otherPair u = otherPair v from
    by simpa [cycleOf] using hm) with hz | hz
  · exact (split_ne_other hu (he.trans hz.symm)).elim
  · exact hz

private theorem split_eq_of_other_eq {P : Input n} {u v : Gluing n} (hu : u ∈ gluings P)
    (h : cycleOf u = cycleOf v) (he : splitPair u = otherPair v) : otherPair u = splitPair v := by
  have hm : otherPair u ∈ cycleOf u := by simp [cycleOf]
  rw [h] at hm
  rcases (show otherPair u = splitPair v ∨ otherPair u = otherPair v from
    by simpa [cycleOf] using hm) with hz | hz
  · exact hz
  · exact (split_ne_other hu (he.trans hz.symm)).elim

private theorem eq_of_split_eq {P : Input n} {u v : Gluing n} (hu : u ∈ gluings P)
    (hv : v ∈ gluings P) (h : cycleOf u = cycleOf v) (he : splitPair u = splitPair v) : u = v := by
  have he' := other_eq_of_split_eq hu h he
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases v with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  obtain ⟨hab, hc, hd⟩ := mem_gluings_iff.mp hu
  obtain ⟨hab', hc', hd'⟩ := mem_gluings_iff.mp hv
  have hn := glued_distinct hc hd
  rcases pair_eq_cases hn.ab he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases pair_eq_cases hn.cd he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have hNeg : orient (P.pt a) (P.pt b) (P.pt d) < 0 := hd.1
      exact (hNeg.not_gt hc'.1).elim
  · exact (lt_asymm hab hab').elim

def ConvexCycle (P : Input n) (q : Cycle n) : Prop :=
  InConvexPosition (pts P (cycleVertices q))

private theorem convex_of_second_split {P : Input n} {u v : Gluing n} (hu : u ∈ gluings P)
    (hv : v ∈ gluings P) (h : cycleOf v = cycleOf u) (he : splitPair v = otherPair u) :
    ConvexCycle P (cycleOf u) := by
  have he' := split_eq_of_other_eq hv h he
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases v with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  obtain ⟨_, hc, hd⟩ := mem_gluings_iff.mp hu
  obtain ⟨_, hc', hd'⟩ := mem_gluings_iff.mp hv
  have hn := glued_distinct hc' hd'
  have hlt := alternate_order hc hd
  simp only [ConvexCycle, cycleVertices_mk]
  rcases pair_eq_cases hn.ab he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases pair_eq_cases hn.cd he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (((lt_trans hc'.1 hlt).trans hd'.1).false).elim
    · exact convex_of_alternate_signs hc hd hd'.1 hc'.1
  · rcases pair_eq_cases hn.cd he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact convex_of_alternate_signs hc hd hc'.flip.1 hd'.flip.1
    · exact (((lt_trans hd'.flip.1 hlt).trans hc'.flip.1).false).elim

private theorem second_split_of_convex {P : Input n} (hGP : GeneralPosition P)
    (hx : Function.Injective (fun i => (P.pt i).1)) {u : Gluing n} (hu : u ∈ gluings P)
    (h : ConvexCycle P (cycleOf u)) :
    ∃ v ∈ gluings P, cycleOf v = cycleOf u ∧ splitPair v = otherPair u := by
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  obtain ⟨_, hc, hd⟩ := mem_gluings_iff.mp hu
  have hn := glued_distinct hc hd
  simp only [ConvexCycle, cycleVertices_mk] at h
  obtain ⟨hA, hB⟩ := convex_alternate_signs hGP hc hd h
  obtain ⟨hP, hN⟩ := alternate_partners hGP hc hd hA hB
  rcases lt_or_gt_of_ne (fun he => hn.cd (hx he)) with hcd | hdc
  · refine ⟨⟨(c, d), (b, a)⟩, mem_gluings_iff.mpr ⟨hcd, hP, hN⟩, ?_, rfl⟩
    ext i
    simp [cycleOf, splitPair, otherPair, pair_comm b a, or_comm]
  · refine ⟨⟨(d, c), (a, b)⟩, mem_gluings_iff.mpr ⟨hdc, hN.flip, hP.flip⟩, ?_, ?_⟩
    · ext i
      simp [cycleOf, splitPair, otherPair, pair_comm d c, or_comm]
    · exact pair_comm d c

def cycles (P : Input n) : Finset (Cycle n) := (gluings P).image cycleOf

theorem cycleVertices_card {P : Input n} {q : Cycle n} (hq : q ∈ cycles P) :
    (cycleVertices q).card = 4 := by
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
  rcases g with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  obtain ⟨_, hc, hd⟩ := mem_gluings_iff.mp hg
  have hn := glued_distinct hc hd
  simp [Finset.card_insert_of_notMem, hn.ab, hn.ac, hn.ad, hn.bc, hn.bd, hn.cd]

theorem convexCycle_emptyHull {P : Input n} (hGP : GeneralPosition P) {q : Cycle n}
    (hq : q ∈ cycles P) (hC : ConvexCycle P q) : InEmptyConvexPosition P (cycleVertices q) := by
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
  rcases g with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  obtain ⟨_, hc, hd⟩ := mem_gluings_iff.mp hg
  simp only [ConvexCycle, cycleVertices_mk] at hC
  rw [cycleVertices_mk]
  refine ⟨hC, ?_⟩
  obtain ⟨hA, hB⟩ := convex_alternate_signs hGP hc hd hC
  have hHull := convex_glued_hull hc hd hA hB
  intro z hz
  have hzHull := interior_subset hz
  rw [hHull] at hzHull
  have hCCW := ccw_of_alternate_signs hc hd hA hB
  have hFirst {r s t u : Fin n} (h : CCW P [r, s, t, u])
      (he : ([r, s, t, u] : List (Fin n)).toFinset = {a, b, c, d})
      (hr : P.pt r ∈ interior (convexHull ℝ (pts P {a,b,c,d}))) : False := by
    have hr' : P.pt r ∈ interior (convexHull ℝ (pts P ([r, s, t, u] : List (Fin n)).toFinset)) :=
      by rwa [he]
    have hStrict := Projection.interior_side_pos (ccw_first_edge_support h (by simp : t ∈ [t, u]))
      (interior_mono (ccw_first_edge_supports_hull h).1 hr')
    simp [orient] at hStrict
  have hzVerts : z = a ∨ z = b ∨ z = c ∨ z = d := glued_only_vertices hGP hc hd hzHull
  rcases hzVerts with h | h | h | h
  · rw [h] at hz
    exact hFirst hCCW (by ext i; simp [or_comm, or_left_comm]) hz
  · exact hFirst (ccw_append_comm (l := [a, d]) (r := [b, c]) hCCW)
      (by ext i; simp [or_left_comm]) (by rw [h] at hz; exact hz)
  · exact hFirst (ccw_append_comm (l := [a, d, b]) (r := [c]) hCCW)
      (by ext i; simp [or_comm, or_left_comm]) (by rw [h] at hz; exact hz)
  · exact hFirst (ccw_append_comm (l := [a]) (r := [d, b, c]) hCCW)
      (by ext i; simp [or_comm, or_left_comm]) (by rw [h] at hz; exact hz)

def convexCycles (P : Input n) : Finset (Cycle n) := by
  classical
  exact (cycles P).filter (ConvexCycle P)

def nonconvexCycles (P : Input n) : Finset (Cycle n) := by
  classical
  exact (cycles P).filter fun q => ¬ ConvexCycle P q

private theorem ccw4_gluing {P : Input n} {a b c d : Fin n}
    (h : CCW P [a, d, b, c]) (he : IsEmptyHull P {a, b, c, d}) :
    Partner P true a b c ∧ Partner P false a b d := by
  have hEmpty (u v w : Fin n) (hu : u ∈ ({a,b,c,d} : Finset (Fin n)))
      (hv : v ∈ ({a,b,c,d} : Finset (Fin n))) (hw : w ∈ ({a,b,c,d} : Finset (Fin n))) :
      Projection.EmptyTriangle P u v w := by
    have hSub : Projection.triangle (P.pt u) (P.pt v) (P.pt w) ⊆
        convexHull ℝ (pts P {a,b,c,d}) := by
      refine convexHull_mono ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, rfl⟩
      · exact ⟨w, hw, rfl⟩
    exact fun z hz => he z (interior_mono hSub hz)
  refine ⟨⟨h a b c (by simp), hEmpty a b c (by simp) (by simp) (by simp)⟩,
    ⟨?_, hEmpty a b d (by simp) (by simp) (by simp)⟩⟩
  change orient (P.pt a) (P.pt b) (P.pt d) < 0
  rw [orient_swap_last]
  exact neg_neg_of_pos (h a d b (by simp))

private theorem otherPair_eq_vertices_sdiff {P : Input n} (g : Gluing n) (hg : g ∈ gluings P) :
    otherPair g = cycleVertices (cycleOf g) \ splitPair g := by
  rcases g with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  obtain ⟨_, hc, hd⟩ := mem_gluings_iff.mp hg
  have hn := glued_distinct hc hd
  ext z
  simp only [splitPair, otherPair, cycleVertices_mk, pair, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hn.ac.symm, hn.bc.symm⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hn.ad.symm, hn.bd.symm⟩
  · rintro ⟨hm, ha, hb⟩
    exact (hm.resolve_left ha).resolve_left hb

private theorem cycle_eq_of_vertices_eq_of_split_eq {P : Input n} {u v : Gluing n}
    (hu : u ∈ gluings P) (hv : v ∈ gluings P) (h : cycleVertices (cycleOf u) = cycleVertices (cycleOf v))
    (he : splitPair u = splitPair v) : cycleOf u = cycleOf v := by
  have ho : otherPair u = otherPair v := by
    rw [otherPair_eq_vertices_sdiff u hu, otherPair_eq_vertices_sdiff v hv, h, he]
  simp [cycleOf, he, ho]

private theorem edge_case {a b c d u v : Fin n}
    (hU : u ∈ ({a, b, c, d} : Finset (Fin n))) (hV : v ∈ ({a,b,c,d} : Finset (Fin n)))
    (hne : u ≠ v) (hAB : pair u v ≠ pair a b) (hCD : pair u v ≠ pair c d) :
    ((u = a ∧ v = d) ∨ (u = d ∧ v = a)) ∨
      ((u = d ∧ v = b) ∨ (u = b ∧ v = d)) ∨
      ((u = b ∧ v = c) ∨ (u = c ∧ v = b)) ∨ ((u = c ∧ v = a) ∨ (u = a ∧ v = c)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU hV
  rcases hU with rfl | rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl | rfl <;>
    simp_all [pair_comm]

private theorem no_glued_support {P : Input n} {a b c d u v : Fin n} {s : Finset (Fin n)}
    (hc : Partner P true a b c) (hd : Partner P false a b d) (hC : c ∈ s) (hD : d ∈ s)
    (hSide : ∀ z ∈ s, 0 ≤ orient (P.pt u) (P.pt v) (P.pt z))
    (he : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) : False := by
  rcases he with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> subst u v
  · have hNeg : orient (P.pt a) (P.pt b) (P.pt d) < 0 := hd.1
    exact hNeg.not_ge (hSide d hD)
  · have hPos : 0 < orient (P.pt a) (P.pt b) (P.pt c) := hc.1
    have hOther := hSide c hC
    rw [orient_swap (P.pt b) (P.pt a), neg_nonneg] at hOther
    exact hPos.not_ge hOther

private theorem ccw_left_all {P : Input n} {u v : Fin n} {rest : List (Fin n)}
    (h : CCW P (u :: v :: rest)) {z : Fin n} (hz : z ∈ u :: v :: rest) :
    0 ≤ orient (P.pt u) (P.pt v) (P.pt z) := by
  rcases List.mem_cons.mp hz with rfl | hz
  · simp [orient]
  rcases List.mem_cons.mp hz with rfl | hz
  · simp [orient, mul_comm]
  · exact (ccw_first_edge_support h hz).le

private theorem split_mem_of_convex_vertices_eq {P : Input n} (hGP : GeneralPosition P)
    {u v : Gluing n} (hu : u ∈ gluings P) (hv : v ∈ gluings P) (hC : ConvexCycle P (cycleOf u))
    (hV : cycleVertices (cycleOf v) = cycleVertices (cycleOf u)) : splitPair v ∈ cycleOf u := by
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases v with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  obtain ⟨_, hc, hd⟩ := mem_gluings_iff.mp hu
  obtain ⟨_, hc', hd'⟩ := mem_gluings_iff.mp hv
  simp only [ConvexCycle, cycleVertices_mk] at hC
  simp only [cycleVertices_mk] at hV
  obtain ⟨hA, hB⟩ := convex_alternate_signs hGP hc hd hC
  have h₀ := ccw_of_alternate_signs hc hd hA hB
  have h₁ : CCW P [d, b, c, a] := ccw_append_comm (l := [a]) (r := [d, b, c]) h₀
  have h₂ : CCW P [b, c, a, d] := ccw_append_comm (l := [a, d]) (r := [b, c]) h₀
  have h₃ : CCW P [c, a, d, b] := ccw_append_comm (l := [a, d, b]) (r := [c]) h₀
  have hAD (z : Fin n) (hz : z ∈ ({a,b,c,d} : Finset (Fin n))) :
      0 ≤ orient (P.pt a) (P.pt d) (P.pt z) :=
    ccw_left_all h₀ (by simpa [or_comm, or_left_comm] using hz)
  have hDB (z : Fin n) (hz : z ∈ ({a,b,c,d} : Finset (Fin n))) :
      0 ≤ orient (P.pt d) (P.pt b) (P.pt z) :=
    ccw_left_all h₁ (by simpa [or_comm, or_left_comm] using hz)
  have hBC (z : Fin n) (hz : z ∈ ({a,b,c,d} : Finset (Fin n))) :
      0 ≤ orient (P.pt b) (P.pt c) (P.pt z) :=
    ccw_left_all h₂ (by simpa [or_comm, or_left_comm] using hz)
  have hCA (z : Fin n) (hz : z ∈ ({a,b,c,d} : Finset (Fin n))) :
      0 ≤ orient (P.pt c) (P.pt a) (P.pt z) :=
    ccw_left_all h₃ (by simpa [or_comm, or_left_comm] using hz)
  have ha' : a' ∈ ({a,b,c,d} : Finset (Fin n)) := by rw [← hV]; simp
  have hb' : b' ∈ ({a,b,c,d} : Finset (Fin n)) := by rw [← hV]; simp
  have hcV : c' ∈ ({a,b,c,d} : Finset (Fin n)) := by rw [← hV]; simp
  have hdV : d' ∈ ({a,b,c,d} : Finset (Fin n)) := by rw [← hV]; simp
  simp only [cycleOf, splitPair, otherPair, Finset.mem_insert, Finset.mem_singleton]
  by_contra! hNot
  rcases edge_case ha' hb' (glued_distinct hc' hd').ab hNot.1 hNot.2 with he | he | he | he
  · exact no_glued_support hc' hd' hcV hdV hAD he
  · exact no_glued_support hc' hd' hcV hdV hDB he
  · exact no_glued_support hc' hd' hcV hdV hBC he
  · exact no_glued_support hc' hd' hcV hdV hCA he

theorem convexCycles_vertices_injOn {P : Input n} (hGP : GeneralPosition P)
    (hx : Function.Injective (fun i => (P.pt i).1)) :
    Set.InjOn cycleVertices (convexCycles P : Set (Cycle n)) := by
  intro q hq q' hq' hV
  obtain ⟨hq, hC⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq', _⟩ := Finset.mem_filter.mp hq'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq'
  have h := split_mem_of_convex_vertices_eq hGP hu hv hC hV.symm
  simp only [cycleOf, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with he | he
  · exact cycle_eq_of_vertices_eq_of_split_eq hu hv hV he.symm
  · obtain ⟨w, hw, hwC, hwSplit⟩ := second_split_of_convex hGP hx hu hC
    exact hwC.symm.trans (cycle_eq_of_vertices_eq_of_split_eq hw hv
      ((congrArg cycleVertices hwC).trans hV) (hwSplit.trans he.symm))

theorem convexCycles_vertices {P : Input n} (hGP : GeneralPosition P)
    (hx : Function.Injective (fun i => (P.pt i).1)) :
    (convexCycles P).image cycleVertices =
      (EmptyDagSolve.actualPolygons P).filter (fun s => s.card = 4) := by
  ext s
  simp only [Finset.mem_image, convexCycles, Finset.mem_filter, EmptyDagSolve.mem_actualPolygons]
  constructor
  · rintro ⟨q, ⟨hq, hc⟩, rfl⟩
    exact ⟨⟨by rw [cycleVertices_card hq]; decide, convexCycle_emptyHull hGP hq hc⟩, cycleVertices_card hq⟩
  · rintro ⟨⟨hLen, hEmpty⟩, hCard⟩
    obtain ⟨p, qs, hq, _, hSet, hList⟩ := Projection.empty_subset_clique P hx hGP s hEmpty hLen
    rw [hCard] at hList
    cases qs with
    | nil => simp at hList
    | cons r rest =>
      cases rest with
      | nil => simp at hList
      | cons t rest =>
        cases rest with
        | nil => simp at hList
        | cons u rest =>
          cases rest with
          | cons k rest => simp at hList
          | nil =>
            have hCCW : CCW P [p, r.val, t.val, u.val] := Projection.clique_ccw hq
            have hV : ({p, t.val, u.val, r.val} : Finset (Fin n)) = s := by
              rw [← hSet]
              ext i
              simp [or_left_comm, or_comm]
            have ⟨hc, hd⟩ := ccw4_gluing hCCW (by rw [hV]; exact hEmpty.2)
            let g : Gluing n := ⟨(p, t.val), (u.val, r.val)⟩
            have hg : g ∈ gluings P := mem_gluings_iff.mpr ⟨t.property, hc, hd⟩
            refine ⟨cycleOf g, ⟨Finset.mem_image_of_mem _ hg, ?_⟩, ?_⟩
            · change InConvexPosition (pts P (cycleVertices (cycleOf ⟨(p, t.val), (u.val, r.val)⟩)))
              rw [cycleVertices_mk, hV]
              exact hEmpty.1
            · exact (cycleVertices_mk p t.val u.val r.val).trans hV

theorem convexCycles_card {P : Input n} (hGP : GeneralPosition P)
    (hx : Function.Injective (fun i => (P.pt i).1)) : (convexCycles P).card =
      ((EmptyDagSolve.actualPolygons P).filter (fun s => s.card = 4)).card := by
  rw [← convexCycles_vertices hGP hx, (Finset.card_image_iff).mpr (convexCycles_vertices_injOn hGP hx)]

def splits (P : Input n) (q : Cycle n) : Finset (Gluing n) :=
  (gluings P).filter fun g => cycleOf g = q

theorem count_splits {P : Input n} (hGP : GeneralPosition P)
    (hx : Function.Injective (fun i => (P.pt i).1)) {q : Cycle n} (hq : q ∈ cycles P) :
    (splits P q).card = if ConvexCycle P q then 2 else 1 := by
  classical
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
  by_cases h : ConvexCycle P (cycleOf u)
  · obtain ⟨v, hv, hvCycle, hvSplit⟩ := second_split_of_convex hGP hx hu h
    have huv : u ≠ v := fun he => split_ne_other hu ((congrArg splitPair he).trans hvSplit)
    have he : splits P (cycleOf u) = {u, v} := by
      ext w
      simp only [splits, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwCycle⟩
        rcases split_eq_or_other hwCycle with hwu | hwv
        · exact Or.inl (eq_of_split_eq hw hu hwCycle hwu)
        · exact Or.inr (eq_of_split_eq hw hv (hwCycle.trans hvCycle.symm) (hwv.trans hvSplit.symm))
      · rintro (rfl | rfl)
        · exact ⟨hu, rfl⟩
        · exact ⟨hv, hvCycle⟩
    simp [h, he, huv]
  · have he : splits P (cycleOf u) = {u} := by
      ext w
      simp only [splits, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwCycle⟩
        rcases split_eq_or_other hwCycle with hwSplit | hwSplit
        · exact eq_of_split_eq hw hu hwCycle hwSplit
        · exact (h (convex_of_second_split hu hw hwCycle hwSplit)).elim
      · rintro rfl
        exact ⟨hu, rfl⟩
    simp [h, he]

theorem two_convex_add_nonconvex {P : Input n} (hGP : GeneralPosition P)
    (hx : Function.Injective (fun i => (P.pt i).1)) :
    (∑ ab ∈ diagonals P, (partners P true ab.1 ab.2).card * (partners P false ab.1 ab.2).card) =
      2 * (convexCycles P).card + (nonconvexCycles P).card := by
  classical
  rw [← gluing_count]
  have hFibers : (gluings P).card = ∑ q ∈ cycles P, (splits P q).card :=
    Finset.card_eq_sum_card_fiberwise (f := cycleOf)
      (fun q hq => Finset.mem_image_of_mem _ hq)
  rw [hFibers]
  calc
    (∑ q ∈ cycles P, (splits P q).card) = ∑ q ∈ cycles P, if ConvexCycle P q then 2 else 1 :=
      Finset.sum_congr rfl fun q hq => count_splits hGP hx hq
    _ = (∑ _q ∈ convexCycles P, 2) + (∑ _q ∈ nonconvexCycles P, 1) := by
      rw [convexCycles, nonconvexCycles, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : ConvexCycle P q <;> simp [h]
    _ = _ := by simp [Nat.mul_comm]

theorem nonconvexCycles_card {P : Input n} (hGP : GeneralPosition P)
    (hx : Function.Injective (fun i => (P.pt i).1)) :
    (nonconvexCycles P).card =
      (∑ ab ∈ diagonals P, (partners P true ab.1 ab.2).card * (partners P false ab.1 ab.2).card) -
        2 * (convexCycles P).card := by
  rw [two_convex_add_nonconvex hGP hx]
  omega

theorem gluing_count_le (P : Input n) : (gluings P).card ≤ n ^ 4 := by
  have h := Finset.card_le_card (Finset.subset_univ (gluings P))
  have hUniv : (Finset.univ : Finset (Gluing n)).card = n ^ 4 := by
    simp [Fintype.card_sigma, Fintype.card_prod]
    ring
  exact h.trans_eq hUniv

theorem gluing_count_bits (P : Input n) {bits : Nat} (hBits : n ≤ 2 ^ bits) :
    (∑ ab ∈ diagonals P, (partners P true ab.1 ab.2).card * (partners P false ab.1 ab.2).card)
      < 2 ^ (4 * bits + 1) := by
  rw [← gluing_count]
  apply (gluing_count_le P).trans_lt
  have h := Nat.pow_le_pow_left hBits 4
  rw [← Nat.pow_mul, Nat.mul_comm bits 4] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem cycles_eq_empty_of_lt_four (P : Input n) (hn : n < 4) : cycles P = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have h := Finset.card_le_univ (cycleVertices q)
  simp only [Fintype.card_fin, cycleVertices_card hq] at h
  omega

end ConvexLean.EmptyQuadIncidence
