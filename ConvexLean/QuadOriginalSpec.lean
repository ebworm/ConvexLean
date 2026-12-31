import ConvexLean.QuadCycles

/-! The geometric quadrilateral cycles do not depend on how the two
endpoints of each splitting diagonal are ordered for the computation. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Projection (EmptyTriangle triangle)
open scoped Classical

variable {n : Nat}

def geometricGluings (P : Input n) : Finset (Gluing n) :=
  Finset.univ.filter fun g =>
    Partner P true g.1.1 g.1.2 g.2.1 ∧ Partner P false g.1.1 g.1.2 g.2.2

def geometricCycles (P : Input n) : Finset (Cycle n) := (geometricGluings P).image cycleOf

def geometricConvexCycles (P : Input n) : Finset (Cycle n) := (geometricCycles P).filter (ConvexCycle P)

def geometricNonconvexCycles (P : Input n) : Finset (Cycle n) :=
  (geometricCycles P).filter fun q => ¬ ConvexCycle P q

private theorem cycleOf_reversed (a b c d : Fin n) :
    cycleOf ⟨(b, a), (d, c)⟩ = cycleOf ⟨(a, b), (c, d)⟩ := by
  change ({({b, a} : Finset (Fin n)), {d, c}} : Cycle n) = {({a, b} : Finset (Fin n)), {c, d}}
  rw [Finset.pair_comm b a, Finset.pair_comm d c]

theorem geometricCycles_eq_cycles (P : Input n) (hx : Function.Injective fun z => (P.pt z).1) :
    geometricCycles P = cycles P := by
  ext q
  simp only [geometricCycles, cycles, Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases g with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have hPartners : Partner P true a b c ∧ Partner P false a b d := by simpa [geometricGluings] using hg
    have hne := (glued_distinct hPartners.1 hPartners.2).ab
    rcases lt_or_gt_of_ne (fun he => hne (hx he)) with h | h
    · exact ⟨⟨(a, b), (c, d)⟩, by
        simpa [gluings, diagonals, Finset.mem_sigma, Finset.mem_product] using And.intro h hPartners, rfl⟩
    · have hPos : Partner P true b a d := hPartners.2.flip
      have hNeg : Partner P false b a c := hPartners.1.flip
      exact ⟨⟨(b, a), (d, c)⟩, by
        simpa [gluings, diagonals, Finset.mem_sigma, Finset.mem_product] using And.intro h (And.intro hPos hNeg),
        cycleOf_reversed a b c d⟩
  · rintro ⟨g, hg, rfl⟩
    rcases g with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have h : (P.pt a).1 < (P.pt b).1 ∧ Partner P true a b c ∧ Partner P false a b d := by
      simpa [gluings, diagonals, Finset.mem_sigma, Finset.mem_product] using hg
    exact ⟨⟨(a, b), (c, d)⟩, by simpa [geometricGluings] using h.2, rfl⟩

private theorem pts_three (P : Input n) (a b c : Fin n) :
    pts P {a, b, c} = {P.pt a, P.pt b, P.pt c} := by
  ext z
  simp [pts, Set.image_insert_eq]

private theorem emptyTriangle_sheared (P : Input n) (a b c : Fin n) :
    EmptyTriangle (sheared P) a b c ↔ EmptyTriangle P a b c := by
  simpa only [IsEmptyHull, pts_three, EmptyTriangle, triangle] using emptyHull_sheared_iff P {a, b, c}

theorem partner_sheared_iff (P : Input n) (pos : Bool) (a b c : Fin n) :
    Partner (sheared P) pos a b c ↔ Partner P pos a b c := by
  have hOrient : orient ((sheared P).pt a) ((sheared P).pt b) ((sheared P).pt c) =
      orient (P.pt a) (P.pt b) (P.pt c) := orient_shear _ _ _ _
  simp only [Partner, emptyTriangle_sheared, hOrient]

theorem geometricCycles_sheared (P : Input n) : geometricCycles (sheared P) = geometricCycles P := by
  unfold geometricCycles
  congr 1
  ext g
  simp [geometricGluings, partner_sheared_iff]

theorem geometricConvexCycles_eq (P : Input n) :
    geometricConvexCycles P = convexCycles (sheared P) := by
  have h := (geometricCycles_eq_cycles (sheared P) (sheared_x_injective P)).symm.trans
    (geometricCycles_sheared P)
  ext q
  simp only [geometricConvexCycles, convexCycles, h, Finset.mem_filter, ConvexCycle, position_sheared_iff]

theorem geometricNonconvexCycles_eq (P : Input n) :
    geometricNonconvexCycles P = nonconvexCycles (sheared P) := by
  have h := (geometricCycles_eq_cycles (sheared P) (sheared_x_injective P)).symm.trans
    (geometricCycles_sheared P)
  ext q
  simp [geometricNonconvexCycles, nonconvexCycles, h, ConvexCycle, position_sheared_iff] <;>
    exact Finset.mem_filter

end ConvexLean.EmptyQuadIncidence
