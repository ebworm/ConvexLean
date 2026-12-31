import ConvexLean.AreaUpperBoundaryClip
import ConvexLean.AreaBridgeSegments

/-! A child's strict witness survives precisely when it lies strictly on
its side of the bridge. Sorted child witnesses can be checked in one pass
over the coalesced seam. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

theorem mergedStrict_left_at {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : SpatialBridge (Fin n)) (hL : bridge.left ∈ L) (hR : bridge.right ∈ R)
    (hTie : value (bridge.abscissa, y) (lift bridge.left) = value (bridge.abscissa, y) (lift bridge.right))
    (hMax : ∀ w ∈ L ∪ R, value (bridge.abscissa, y) (lift w) ≤ value (bridge.abscissa, y) (lift bridge.left))
    (site : Fin n) (hSite : site ∈ L) (x : ℝ)
    (hLocal : ∀ w ∈ L, w ≠ site → value (x, y) (lift w) < value (x, y) (lift site)) :
    (∀ w ∈ L ∪ R, w ≠ site → value (x, y) (lift w) < value (x, y) (lift site)) ↔ x < bridge.abscissa := by
  constructor
  · intro h
    have hWeak : ∀ w ∈ L ∪ R, value (x, y) (lift w) ≤ value (x, y) (lift site) := by
      intro w hw
      rcases eq_or_ne w site with rfl | hNe
      · exact le_rfl
      · exact (h w hw hNe).le
    have hx := ((mergedOptimum_left_at lift hX y L R hSep bridge hL hR hTie hMax site hSite x).mp hWeak).1
    apply hx.lt_of_ne
    intro he
    have hb := h bridge.right (Finset.mem_union_right _ hR) (hSep site hSite bridge.right hR).ne'
    rw [he, ← hTie] at hb
    exact hb.not_ge (hMax site (Finset.mem_union_left _ hSite))
  · intro hx w hw hNe
    rcases Finset.mem_union.mp hw with hw | hw
    · exact hLocal w hw hNe
    · have hOther := (spatialBridge_partition lift hX y hSep bridge hL hR hTie hMax).1 x hx w hw
      rcases eq_or_ne bridge.left site with he | he
      · simpa only [he] using hOther
      · exact hOther.trans (hLocal bridge.left hL he)

theorem mergedStrict_right_at {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : SpatialBridge (Fin n)) (hL : bridge.left ∈ L) (hR : bridge.right ∈ R)
    (hTie : value (bridge.abscissa, y) (lift bridge.left) = value (bridge.abscissa, y) (lift bridge.right))
    (hMax : ∀ w ∈ L ∪ R, value (bridge.abscissa, y) (lift w) ≤ value (bridge.abscissa, y) (lift bridge.left))
    (site : Fin n) (hSite : site ∈ R) (x : ℝ)
    (hLocal : ∀ w ∈ R, w ≠ site → value (x, y) (lift w) < value (x, y) (lift site)) :
    (∀ w ∈ L ∪ R, w ≠ site → value (x, y) (lift w) < value (x, y) (lift site)) ↔ bridge.abscissa < x := by
  constructor
  · intro h
    have hWeak : ∀ w ∈ L ∪ R, value (x, y) (lift w) ≤ value (x, y) (lift site) := by
      intro w hw
      rcases eq_or_ne w site with rfl | hNe
      · exact le_rfl
      · exact (h w hw hNe).le
    have hx := ((mergedOptimum_right_at lift hX y L R hSep bridge hL hR hTie hMax site hSite x).mp hWeak).1
    apply hx.lt_of_ne
    intro he
    have ha := h bridge.left (Finset.mem_union_left _ hL) (hSep bridge.left hL site hSite).ne
    rw [← he] at ha
    exact ha.not_ge (hMax site (Finset.mem_union_right _ hSite))
  · intro hx w hw hNe
    rcases Finset.mem_union.mp hw with hw | hw
    · have hOther := (spatialBridge_partition lift hX y hSep bridge hL hR hTie hMax).2 x hx w hw
      rcases eq_or_ne bridge.right site with he | he
      · simpa only [he] using hOther
      · exact hOther.trans (hLocal bridge.right hR he)
    · exact hLocal w hw hNe

structure UpperHullWitness (n : Nat) where
  site : Fin n
  query : Point

private def keepUpperWitness {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (w : UpperHullWitness n) (piece : BridgeSegment n) : Bool :=
  let abscissa := (bridgeLine (lift piece.left) (lift piece.right)).eval w.query.2
  if isLeft w.site then decide (w.query.1 < abscissa) else decide (abscissa < w.query.1)

def filterUpperWitnesses {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool) :
    List (UpperHullWitness n) → List (BridgeSegment n) → Counted (List (UpperHullWitness n))
  | [], _ => ⟨[], 4⟩
  | _, [] => ⟨[], 4⟩
  | w :: witnesses, p :: pieces =>
    if (p.top.map fun top => decide (top < w.query.2)).getD false then
      let rest := filterUpperWitnesses lift isLeft (w :: witnesses) pieces
      ⟨rest.out, rest.steps + 24⟩
    else
      let rest := filterUpperWitnesses lift isLeft witnesses (p :: pieces)
      ⟨if keepUpperWitness lift isLeft w p then w :: rest.out else rest.out, rest.steps + 52⟩
termination_by witnesses pieces => witnesses.length + pieces.length
decreasing_by all_goals simp_wf

theorem filterUpperWitnesses_steps {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (witnesses : List (UpperHullWitness n)) (pieces : List (BridgeSegment n)) :
    (filterUpperWitnesses lift isLeft witnesses pieces).steps ≤ 52 * witnesses.length + 24 * pieces.length + 4 := by
  induction witnesses generalizing pieces with
  | nil => simp [filterUpperWitnesses]
  | cons w witnesses ih =>
    induction pieces with
    | nil => simp [filterUpperWitnesses]
    | cons p pieces ihPieces =>
      by_cases hp : ((p.top.map fun top => decide (top < w.query.2)).getD false) = true
      · simp only [filterUpperWitnesses, ite_eq_left hp, List.length_cons]
        simp only [List.length_cons] at ihPieces
        omega
      · have hTail := ih (p :: pieces)
        simp only [filterUpperWitnesses, ite_eq_right hp, List.length_cons] at ⊢
        simp only [List.length_cons] at hTail
        omega

end ConvexLean.AreaEnvelope
