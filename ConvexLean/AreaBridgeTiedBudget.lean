import ConvexLean.AreaBridgeEventCharge
import ConvexLean.AreaUpperSupportFace

/-! The total number of tied vertices at events with at least three
contacts is linear. Use the upper edges of the union face to charge the
vertices, including vertices tied across the two child hulls. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

set_option maxHeartbeats 650000 in
theorem bridgeTiedVolume_le {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (hExtreme : Set.range lift ⊆ (convexHull ℝ (Set.range lift)).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (times : Finset ℝ) (query : ℝ → Point) (top : ℝ → Fin n)
    (hY : ∀ y ∈ times, (query y).2 = y)
    (hSupport : ∀ y ∈ times, ∀ w, value (query y) (lift w) ≤ value (query y) (lift (top y)))
    (face : ℝ → Finset (Fin n))
    (hFace : ∀ y ∈ times, ∀ i, i ∈ face y ↔ value (query y) (lift i) = value (query y) (lift (top y)))
    (hBig : ∀ y ∈ times, 3 ≤ (face y).card) : (∑ y ∈ times, (face y).card) ≤ 12 * n := by
  let S := Set.range lift
  let edges : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => e.1 < e.2 ∧ UpperHullEdge S (lift e.1) (lift e.2))
  let active (y : ℝ) := edges.filter (fun e => e.1 ∈ face y ∧ e.2 ∈ face y)
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
  have hOrder (e : Fin n × Fin n) (he : e ∈ edges) := hX (Finset.mem_filter.mp he).2.1
  have hExposed (e : Fin n × Fin n) (he : e ∈ edges) := (Finset.mem_filter.mp he).2.2
  have hGeneric (e : Fin n × Fin n) (he : e ∈ edges) (w : Lift) (hw : w ∈ S)
      (ha : w ≠ lift e.1) (hb : w ≠ lift e.2) : orient (lift e.1).1 (lift e.2).1 w.1 ≠ 0 := by
    obtain ⟨i, rfl⟩ := hw
    exact hTurn _ _ i (Finset.mem_filter.mp he).2.1.ne (fun h => ha (congrArg lift h.symm))
      (fun h => hb (congrArg lift h.symm))
  have hEvent (y : ℝ) (hy : y ∈ times) (e : Fin n × Fin n) (he : e ∈ active y) :
      BridgeActive S (lift e.1) (lift e.2) y ∧
        ∃ w ∈ S, w ≠ lift e.1 ∧ w ≠ lift e.2 ∧
          value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) w =
            value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) (lift e.1) := by
    obtain ⟨hEdge, hOne, hTwo⟩ := Finset.mem_filter.mp he
    have hOneEqual := (hFace y hy _).mp hOne
    have hTwoEqual := (hFace y hy _).mp hTwo
    have hx := bridgeLine_unique (lift e.1) (lift e.2) (hOrder e hEdge).ne (hOneEqual.trans hTwoEqual.symm)
    have hAt : (query y).1 = (bridgeLine (lift e.1) (lift e.2)).eval y := by rwa [hY y hy] at hx
    have hPoint : query y = ((bridgeLine (lift e.1) (lift e.2)).eval y, y) := Prod.ext hAt (hY y hy)
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨i, rfl⟩ := hw
      change value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) (lift i) ≤ _
      rw [← hPoint]
      exact (hSupport y hy i).trans_eq hOneEqual.symm
    · have hThird : ∃ i ∈ face y, i ∉ ({e.1, e.2} : Finset (Fin n)) := by
        by_contra! hSmall
        have hCard := (Finset.card_le_card (show face y ⊆ {e.1,e.2} from hSmall)).trans Finset.card_le_two
        have hNot := hBig y hy
        omega
      obtain ⟨i, hi, hNe⟩ := hThird
      have hNe' : i ≠ e.1 ∧ i ≠ e.2 := by simpa using hNe
      refine ⟨lift i, ⟨i, rfl⟩, fun h => hNe'.1 (hLift h), fun h => hNe'.2 (hLift h), ?_⟩
      rw [← hPoint]
      exact ((hFace y hy i).mp hi).trans hOneEqual.symm
  have hCover (y : ℝ) (hy : y ∈ times) : face y ⊆ (active y).image Prod.fst ∪ (active y).image Prod.snd := by
    intro i hi
    have hThere : ∃ j ∈ face y, j ≠ i := by
      by_contra! hSame
      have hCard := Finset.card_le_card (show face y ⊆ {i} from fun k hk => Finset.mem_singleton.mpr (hSame k hk))
      simp only [Finset.card_singleton] at hCard
      have hNot := hBig y hy
      omega
    obtain ⟨j, hj, hDiff⟩ := hThere
    let q := query y
    let v := lift (top y)
    let relation (a b : Lift) := (a ∈ S ∧ value q a = value q v) ∧
      (b ∈ S ∧ value q b = value q v) ∧ UpperHullEdge S a b
    have hBound (w : Lift) (hw : w ∈ S) : value q w ≤ value q v := by
      obtain ⟨k, rfl⟩ := hw
      exact hSupport y hy k
    have hPath : Relation.ReflTransGen relation (lift j) (lift i) :=
      upperSupportFace_graph_connected (Set.finite_range lift) hExtreme q v hBound
        ⟨⟨j, rfl⟩, (hFace y hy j).mp hj⟩ ⟨⟨i, rfl⟩, (hFace y hy i).mp hi⟩
    have hIncidentOfPath (endpoint : Lift) (path : Relation.ReflTransGen relation (lift j) endpoint) :
        endpoint ≠ lift j → ∃ w ∈ S, w ≠ endpoint ∧ value q w = value q v ∧ UpperHullEdge S w endpoint := by
      induction path with
      | refl => exact fun h => (h rfl).elim
      | @tail a b prior hAB ih =>
        intro hNe
        by_cases he : a = b
        · subst b
          exact ih hNe
        · exact ⟨a, hAB.1.1, he, hAB.1.2, hAB.2.2⟩
    have hIncident := hIncidentOfPath (lift i) hPath (fun he => hDiff (hLift he.symm))
    obtain ⟨w, ⟨k, rfl⟩, hNe, hEq, hEdge⟩ := hIncident
    have hk := (hFace y hy k).mpr hEq
    have hNeRank : k ≠ i := fun h => hNe (congrArg lift h)
    rcases lt_or_gt_of_ne hNeRank with hSmall | hLarge
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(k, i), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSmall, hEdge⟩, hk, hi⟩, rfl⟩
    · have hRev : UpperHullEdge S (lift i) (lift k) := by
        obtain ⟨q', hQ⟩ := hEdge
        have hTie := (hQ (lift i) ⟨i, rfl⟩).2.mpr (Or.inr rfl)
        exact ⟨q', fun w hw => by rw [hTie]; exact ⟨(hQ w hw).1, (hQ w hw).2.trans (or_comm ..)⟩⟩
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(i, k), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLarge, hRev⟩, hi, hk⟩, rfl⟩
  exact bridgeEventTotal_vertexBudget times active face hCover
    (bridgeEventTotal_edgeBudget lift hX.injective edges hOrder hExposed hGeneric times active
      (fun _ _ _ he => (Finset.mem_filter.mp he).1) hEvent)

end ConvexLean.AreaEnvelope
