import ConvexLean.AreaBridgeChainEvents
import ConvexLean.AreaIndexedUpperCharges
import ConvexLean.AreaUpperEventBudget

/-! Transfer the geometric event budget to the actual ordered chain,
whose finite stops have no repeated ordinate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

private theorem indexedChainVolume_finite {n : Nat} (lift : Fin n → Lift) (L R : Finset (Fin n))
    (pieces : List (BridgeSegment n)) : indexedChainVolume lift L R pieces =
      ((finiteBridgeEvents pieces).map (fun e => indexedEventVolume lift L R e.2.left e.2.right (some e.1))).sum := by
  induction pieces with
  | nil => rfl
  | cons p tail ih =>
    cases he : p.top <;> simp [indexedChainVolume, finiteBridgeEvents, he, indexedEventVolume] at ih ⊢ <;> rw [ih]

private theorem eventVolume_face {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hPartition : L ∪ R = Finset.univ) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (p : BridgeSegment n) (hL : p.left ∈ L) (hR : p.right ∈ R) (y : ℝ) :
    let q : Point := ((bridgeLine (lift p.left) (lift p.right)).eval y, y)
    indexedEventVolume lift L R p.left p.right (some y) =
      (Finset.univ.filter fun i => value q (lift i) = value q (lift p.left)).card := by
  let q : Point := ((bridgeLine (lift p.left) (lift p.right)).eval y, y)
  let A := L.filter fun i => value q (lift i) = value q (lift p.left)
  let B := R.filter fun i => value q (lift i) = value q (lift p.right)
  have hTie : value q (lift p.left) = value q (lift p.right) := bridgeLine_tie _ _ (hX (hSep _ hL _ hR)).ne y
  have hDisjoint : Disjoint A B := Finset.disjoint_left.mpr fun i hi hj =>
    (lt_irrefl i) (hSep _ (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hj).1)
  have hUnion : A ∪ B = Finset.univ.filter fun i => value q (lift i) = value q (lift p.left) := by
    ext i
    change i ∈ A ∪ B ↔ _
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← hTie]
    have hHere : i ∈ L ∨ i ∈ R := Finset.mem_union.mp (hPartition.symm ▸ Finset.mem_univ i)
    tauto
  change A.card + B.card = _
  rw [← hUnion, Finset.card_union_of_disjoint hDisjoint]

def LargeUpperFaceBudget {n : Nat} (lift : Fin n → Lift) (bound : Nat) : Prop :=
  ∀ (times : Finset ℝ) (query : ℝ → Point) (top : ℝ → Fin n),
    (∀ y ∈ times, (query y).2 = y) →
    (∀ y ∈ times, ∀ w, value (query y) (lift w) ≤ value (query y) (lift (top y))) →
    ∀ face : ℝ → Finset (Fin n),
      (∀ y ∈ times, ∀ i, i ∈ face y ↔ value (query y) (lift i) = value (query y) (lift (top y))) →
      (∀ y ∈ times, 3 ≤ (face y).card) → (∑ y ∈ times, (face y).card) ≤ 3 * bound

theorem largeUpperFaceBudget_of_extreme {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (hExtreme : Set.range lift ⊆ (convexHull ℝ (Set.range lift)).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0) :
    LargeUpperFaceBudget lift (4 * n) := by
  intro times query top hY hSupport face hFace hBig
  simpa only [← Nat.mul_assoc] using bridgeTiedVolume_le lift hX hExtreme hTurn times query top hY hSupport face hFace hBig

set_option maxHeartbeats 850000 in
theorem indexedBridgeChain_budget_of_faces {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (bound : Nat) (hBudget : LargeUpperFaceBudget lift bound)
    (L R : Finset (Fin n)) (hPartition : L ∪ R = Finset.univ) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (caps : Finset ℝ) (pieces : List (BridgeSegment n)) (lower : ℝ) (default : BridgeSegment n)
    (hChain : BridgeChain pieces lower)
    (hReal : ∀ p ∈ pieces, p.left ∈ L ∧ p.right ∈ R ∧ ∀ y, p.contains y → upperPairAt lift (L ∪ R) p.left p.right y)
    (hCharge : ∀ p ∈ pieces, ∀ y, p.top = some y → y ∈ caps ∨ 3 ≤ indexedEventVolume lift L R p.left p.right (some y)) :
    pieces.length ≤ caps.card + bound + 1 ∧ indexedChainVolume lift L R pieces ≤ 2 * caps.card + 3 * bound := by
  let events := finiteBridgeEvents pieces
  let E := events.toFinset
  let times := E.image Prod.fst
  obtain ⟨hOrder, hLen⟩ := bridgeChain_events_order pieces lower hChain
  have hEventN : events.Nodup := hOrder.imp (fun h he => h.ne (congrArg Prod.fst he))
  have hTimeN : (events.map Prod.fst).Nodup := (List.pairwise_map.mpr hOrder).imp (fun h => h.ne)
  have hInject : Set.InjOn Prod.fst (E : Set (ℝ × BridgeSegment n)) := by
    intro a ha b hb he
    exact List.inj_on_of_nodup_map hTimeN (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) he
  have hLookup (y : ℝ) (hy : y ∈ times) : ∃ e ∈ E, e.1 = y := Finset.mem_image.mp hy
  let siteAt (y : ℝ) : BridgeSegment n := if hy : y ∈ times then (Classical.choose (hLookup y hy)).2 else default
  have hAt (y : ℝ) (hy : y ∈ times) : (y, siteAt y) ∈ events := by
    obtain ⟨he, hY⟩ := Classical.choose_spec (hLookup y hy)
    have he' : Classical.choose (hLookup y hy) ∈ events := List.mem_toFinset.mp he
    have hReplace : Classical.choose (hLookup y hy) = (y, siteAt y) := Prod.ext hY (by simp [siteAt, hy])
    exact hReplace ▸ he'
  have hPair (e : ℝ × BridgeSegment n) (he : e ∈ E) : siteAt e.1 = e.2 := by
    have hy : e.1 ∈ times := Finset.mem_image.mpr ⟨e, he, rfl⟩
    have hBoth : (e.1, siteAt e.1) ∈ E := List.mem_toFinset.mpr (hAt _ hy)
    exact congrArg Prod.snd (hInject hBoth he rfl)
  let q (y : ℝ) : Point := ((bridgeLine (lift (siteAt y).left) (lift (siteAt y).right)).eval y, y)
  let face (y : ℝ) := Finset.univ.filter fun i => value (q y) (lift i) = value (q y) (lift (siteAt y).left)
  have hSupport (y : ℝ) (hy : y ∈ times) (w : Fin n) :
      value (q y) (lift w) ≤ value (q y) (lift (siteAt y).left) := by
    obtain ⟨hp, hY⟩ := (finiteBridgeEvents_mem pieces (y, siteAt y)).mp (hAt y hy)
    have hBot : (siteAt y).bottom ≤ y := (bridgeChain_piece_width pieces lower hChain (siteAt y) hp y hY).le
    exact (hReal (siteAt y) hp).2.2 y ⟨hBot, by rw [hY]; exact le_rfl⟩ w (hPartition.symm ▸ Finset.mem_univ w)
  have hCost (y : ℝ) (hy : y ∈ times) :
      indexedEventVolume lift L R (siteAt y).left (siteAt y).right (some y) = (face y).card := by
    obtain ⟨hp, _⟩ := (finiteBridgeEvents_mem pieces (y, siteAt y)).mp (hAt y hy)
    exact eventVolume_face lift hX L R hPartition hSep (siteAt y) (hReal _ hp).1 (hReal _ hp).2.1 y
  let big := times.filter (fun y => 3 ≤ (face y).card)
  have hBig := hBudget big q (fun y => (siteAt y).left) (fun _ _ => rfl)
    (fun y hy => hSupport y (Finset.mem_filter.mp hy).1) face (fun _ _ _ => by simp [face])
    (fun _ hy => (Finset.mem_filter.mp hy).2)
  obtain ⟨hTimes, hVolume⟩ := upperChargedFinsetBudget times caps (fun y => (face y).card) bound (by
    intro y hy
    obtain ⟨hp, hY⟩ := (finiteBridgeEvents_mem pieces (y, siteAt y)).mp (hAt y hy)
    rw [← hCost y hy]
    exact hCharge _ hp y hY) hBig
  have hTimeLen : times.card = events.length := by
    change (E.image Prod.fst).card = _
    rw [Finset.card_image_iff.mpr hInject, List.toFinset_card_of_nodup hEventN]
  have hSum : (∑ y ∈ times, (face y).card) = indexedChainVolume lift L R pieces := by
    rw [Finset.sum_image hInject, indexedChainVolume_finite, ← List.sum_toFinset _ hEventN]
    apply Finset.sum_congr rfl
    intro e he
    rw [← hCost e.1 (Finset.mem_image.mpr ⟨e, he, rfl⟩), hPair e he]
  rw [hTimeLen] at hTimes
  rw [hSum] at hVolume
  exact ⟨hLen.trans (Nat.add_le_add_right hTimes 1), hVolume⟩

theorem indexedBridgeChain_budget {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (hExtreme : Set.range lift ⊆ (convexHull ℝ (Set.range lift)).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (L R : Finset (Fin n)) (hPartition : L ∪ R = Finset.univ) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (caps : Finset ℝ) (pieces : List (BridgeSegment n)) (lower : ℝ) (default : BridgeSegment n)
    (hChain : BridgeChain pieces lower)
    (hReal : ∀ p ∈ pieces, p.left ∈ L ∧ p.right ∈ R ∧ ∀ y, p.contains y → upperPairAt lift (L ∪ R) p.left p.right y)
    (hCharge : ∀ p ∈ pieces, ∀ y, p.top = some y → y ∈ caps ∨ 3 ≤ indexedEventVolume lift L R p.left p.right (some y)) :
    pieces.length ≤ caps.card + 4 * n + 1 ∧ indexedChainVolume lift L R pieces ≤ 2 * caps.card + 12 * n := by
  simpa only [← Nat.mul_assoc] using indexedBridgeChain_budget_of_faces lift hX (4 * n)
    (largeUpperFaceBudget_of_extreme lift hX hExtreme hTurn) L R hPartition hSep caps pieces lower default hChain hReal hCharge

end ConvexLean.AreaEnvelope
