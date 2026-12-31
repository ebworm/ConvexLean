import ConvexLean.AreaChildTiedEdges

/-! Charge tied events through the children. The union may discard
vertices that were extreme in either child. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

set_option maxHeartbeats 700000 in
theorem childTiedEdges_work {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (times : Finset ℝ) (query : ℝ → Point) (top : ℝ → Fin n)
    (hY : ∀ y ∈ times, (query y).2 = y)
    (hSupport : ∀ y ∈ times, ∀ w, value (query y) (lift w) ≤ value (query y) (lift (top y)))
    (face : ℝ → Finset (Fin n))
    (hFace : ∀ y ∈ times, ∀ i, i ∈ face y ↔ value (query y) (lift i) = value (query y) (lift (top y)))
    (hBig : ∀ y ∈ times, 3 ≤ (face y).card) (block : Finset (Fin n)) :
    (∑ y ∈ times, (childTiedEdges lift block (face y ∩ block)).card) ≤ 6 * block.card := by
  let edges := childUpperEdges lift block
  let active (y : ℝ) := childTiedEdges lift block (face y ∩ block)
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
  have hOrder (e : Fin n × Fin n) (he : e ∈ edges) := hX (Finset.mem_filter.mp he).2.1
  have hGeneric (e : Fin n × Fin n) (he : e ∈ edges) (w : Lift) (hw : w ∈ Set.range lift)
      (ha : w ≠ lift e.1) (hb : w ≠ lift e.2) : orient (lift e.1).1 (lift e.2).1 w.1 ≠ 0 := by
    obtain ⟨i, rfl⟩ := hw
    exact hTurn _ _ i (Finset.mem_filter.mp he).2.1.ne (fun h => ha (congrArg lift h.symm)) (fun h => hb (congrArg lift h.symm))
  have hEvent (y : ℝ) (hy : y ∈ times) (e : Fin n × Fin n) (he : e ∈ active y) :
      BridgeActive (Set.range lift) (lift e.1) (lift e.2) y ∧
        ∃ w ∈ Set.range lift, w ≠ lift e.1 ∧ w ≠ lift e.2 ∧
          value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) w =
            value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) (lift e.1) := by
    obtain ⟨hEdge, hOne, hTwo⟩ := Finset.mem_filter.mp he
    have hOneEqual := (hFace y hy _).mp (Finset.mem_inter.mp hOne).1
    have hTwoEqual := (hFace y hy _).mp (Finset.mem_inter.mp hTwo).1
    have hx := bridgeLine_unique (lift e.1) (lift e.2) (hOrder e hEdge).ne (hOneEqual.trans hTwoEqual.symm)
    have hAt : (query y).1 = (bridgeLine (lift e.1) (lift e.2)).eval y := by rwa [hY y hy] at hx
    have hPoint : query y = ((bridgeLine (lift e.1) (lift e.2)).eval y, y) := Prod.ext hAt (hY y hy)
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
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
  have hBudget := bridgeEventTotal_edgeCharge_of_card lift edges (3 * block.card) (childUpperEdges_bound lift hX block)
    (fun e he => (hOrder e he).ne) hGeneric times active (fun _ _ _ he => (Finset.mem_filter.mp he).1) hEvent
  change (∑ y ∈ times, (active y).card) ≤ 6 * block.card
  omega

private theorem cover_edges_count {n : Nat} (vertices : Finset (Fin n)) (edges : Finset (Fin n × Fin n))
    (hCover : vertices ⊆ edges.image Prod.fst ∪ edges.image Prod.snd) : vertices.card ≤ 2 * edges.card := by
  have hOne := Finset.card_le_card hCover
  have hUnion := Finset.card_union_le (edges.image Prod.fst) (edges.image Prod.snd)
  have hFst : (edges.image Prod.fst).card ≤ edges.card := Finset.card_image_le
  have hSnd : (edges.image Prod.snd).card ≤ edges.card := Finset.card_image_le
  omega

set_option maxHeartbeats 750000 in
theorem bridgeTiedVolume_le_children {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (L R : Finset (Fin n)) (hPartition : L ∪ R = Finset.univ) (hDisjoint : Disjoint L R)
    (hExtremeL : lift '' (L : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (L : Set (Fin n)))).extremePoints ℝ)
    (hExtremeR : lift '' (R : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (R : Set (Fin n)))).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (times : Finset ℝ) (query : ℝ → Point) (top : ℝ → Fin n)
    (hY : ∀ y ∈ times, (query y).2 = y)
    (hSupport : ∀ y ∈ times, ∀ w, value (query y) (lift w) ≤ value (query y) (lift (top y)))
    (face : ℝ → Finset (Fin n))
    (hFace : ∀ y ∈ times, ∀ i, i ∈ face y ↔ value (query y) (lift i) = value (query y) (lift (top y)))
    (hBig : ∀ y ∈ times, 3 ≤ (face y).card) : (∑ y ∈ times, (face y).card) ≤ 18 * n := by
  let a (y : ℝ) := childTiedEdges lift L (face y ∩ L)
  let b (y : ℝ) := childTiedEdges lift R (face y ∩ R)
  have hLeft := childTiedEdges_work lift hX hTurn times query top hY hSupport face hFace hBig L
  have hRight := childTiedEdges_work lift hX hTurn times query top hY hSupport face hFace hBig R
  have hDis : ∀ y, Disjoint (face y ∩ L) (face y ∩ R) := fun _ => Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.disjoint_left.mp hDisjoint (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2)
  have hSplit (y : ℝ) : (face y).card = (face y ∩ L).card + (face y ∩ R).card := by
    rw [← Finset.card_union_of_disjoint (hDis y), ← Finset.inter_union_distrib_left, hPartition, Finset.inter_univ]
  have hPer (y : ℝ) (hy : y ∈ times) : (face y).card ≤ 3 * ((a y).card + (b y).card) := by
    have hOne (block : Finset (Fin n))
        (hE : lift '' (block : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (block : Set (Fin n)))).extremePoints ℝ)
        (hM : 2 ≤ (face y ∩ block).card) : (face y ∩ block).card ≤ 2 * (childTiedEdges lift block (face y ∩ block)).card := by
      apply cover_edges_count
      apply childTiedEdges_cover lift hX block (face y ∩ block) hE (query y) (lift (top y))
      · exact fun i _ => hSupport y hy i
      · intro i
        rw [Finset.mem_inter, hFace y hy i, and_comm]
      · exact hM
    have hAtLeast := hBig y hy
    rw [hSplit] at hAtLeast ⊢
    by_cases ha : 2 ≤ (face y ∩ L).card <;> by_cases hb : 2 ≤ (face y ∩ R).card
    · have ha' : (face y ∩ L).card ≤ 2 * (a y).card := hOne L hExtremeL ha
      have hb' : (face y ∩ R).card ≤ 2 * (b y).card := hOne R hExtremeR hb
      omega
    · have ha' : (face y ∩ L).card ≤ 2 * (a y).card := hOne L hExtremeL ha
      omega
    · have hb' : (face y ∩ R).card ≤ 2 * (b y).card := hOne R hExtremeR hb
      omega
    · omega
  have hCard : L.card + R.card = n := by rw [← Finset.card_union_of_disjoint hDisjoint, hPartition]; simp
  change (∑ y ∈ times, (a y).card) ≤ 6 * L.card at hLeft
  change (∑ y ∈ times, (b y).card) ≤ 6 * R.card at hRight
  calc
    _ ≤ ∑ y ∈ times, 3 * ((a y).card + (b y).card) := Finset.sum_le_sum hPer
    _ = 3 * ((∑ y ∈ times, (a y).card) + ∑ y ∈ times, (b y).card) := by rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by omega

end ConvexLean.AreaEnvelope
