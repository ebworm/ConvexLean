import ConvexLean.AreaLeafWriteback

/-! Updating a score layer preserves every other layer and every port
outside the job's physical destinations. -/

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open CutSchedule.SparseCutRuns (Port Result)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (address)
open Cost (Counted)

variable {n H : Nat}

theorem getD_setLayer_self (s : AreaState n) (j : Nat) (values : Scores n) (hj : j < s.size) :
    (s.setIfInBounds j values).getD j #[] = values := by
  have hNew : j < (s.setIfInBounds j values).size := by simpa using hj
  rw [← Array.getElem_eq_getD (h := hNew), Array.getElem_setIfInBounds_self]

theorem getD_setLayer_other (s : AreaState n) (j l : Nat) (values : Scores n) (h : j ≠ l) :
    (s.setIfInBounds j values).getD l #[] = s.getD l #[] := by
  by_cases hl : l < s.size
  · have hNew : l < (s.setIfInBounds j values).size := by simpa using hl
    rw [← Array.getElem_eq_getD (h := hNew), Array.getElem_setIfInBounds_ne hl h, Array.getElem_eq_getD (h := hl)]
  · have hNew : ¬ l < (s.setIfInBounds j values).size := by simpa using hl
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt hNew),
      Array.getElem?_eq_none (Nat.le_of_not_gt hl)]

theorem runLayers_slot {State Value : Type*} (update : Nat → State → Counted State) (view : State → Nat → Value)
    (hOther : ∀ s j l, j ≠ l → view (update j s).out l = view s l) (s : State) (k l : Nat) :
    view (runLayers update k s).out l =
      if l < k then view (update l (runLayers update l s).out).out l else view s l := by
  induction k with
  | zero => simp [runLayers]
  | succ k ih =>
    by_cases h : k = l
    · subst l
      simp only [Nat.lt_succ_self, ite_true, runLayers]
    · change view (update k (runLayers update k s).out).out l = _
      rw [hOther _ _ _ h, ih]
      have he : l < k + 1 ↔ l < k := by omega
      simp only [he]

theorem runLayers_preserves {State : Type*} (update : Nat → State → Counted State) (invariant : State → Prop)
    (hUpdate : ∀ s j, invariant s → invariant (update j s).out) (s : State) (hs : invariant s) (k : Nat) :
    invariant (runLayers update k s).out := by
  induction k with
  | zero => exact hs
  | succ k ih => exact hUpdate _ k ih

theorem updateLeafLayer_other (prep : Prepared H) (rank : Nat) (vertex : Fin n) (size : Option Nat)
    (s : AreaState n) {j l : Nat} (h : j ≠ l) :
    (updateLeafLayer prep rank vertex size j s).out.getD l #[] = s.getD l #[] :=
  getD_setLayer_other _ _ _ _ h

theorem updateLeafLayer_self (prep : Prepared H) (rank : Nat) (vertex : Fin n) (size : Option Nat)
    (s : AreaState n) {l : Nat} (hl : l < s.size) :
    (updateLeafLayer prep rank vertex size l s).out.getD l #[] =
      (applyLeaf prep (s.getD l #[]) rank vertex (size.isNone || l == 0)).out := getD_setLayer_self _ _ _ hl

theorem updateCutLayer_other (B : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (s : AreaState n) {j l : Nat} (h : j ≠ l) :
    (updateCutLayer B prep r vertex vectors size j s).out.getD l #[] = s.getD l #[] := by
  unfold updateCutLayer
  split
  · rfl
  · exact getD_setLayer_other _ _ _ _ h

theorem updateCutLayer_self (B : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (s : AreaState n) {l : Nat} (hl : l < s.size)
    (hActive : (size.isSome && l == 0) = false) :
    (updateCutLayer B prep r vertex vectors size l s).out.getD l #[] =
      (applyCut B prep r vertex vectors (s.getD (if size.isNone then l else l - 1) #[]) (s.getD l #[])).out := by
  simp only [updateCutLayer, hActive, Bool.false_eq_true, ite_false]
  exact getD_setLayer_self _ _ _ hl

theorem updateLeafLayer_shape (prep : Prepared H) (rank : Nat) (vertex : Fin n) (size : Option Nat)
    (s : AreaState n) (j : Nat) (hs : s.HasShape (layerCount size) prep.offsets.total) :
    (updateLeafLayer prep rank vertex size j s).out.HasShape (layerCount size) prep.offsets.total := by
  apply hs.setLayer
  intro hj
  rw [applyLeaf_size]
  exact hs.getD_size (hs.1 ▸ hj)

theorem updateCutLayer_shape (B : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (s : AreaState n) (j : Nat)
    (hs : s.HasShape (layerCount size) prep.offsets.total) :
    (updateCutLayer B prep r vertex vectors size j s).out.HasShape (layerCount size) prep.offsets.total := by
  unfold updateCutLayer
  split
  · exact hs
  · apply hs.setLayer
    intro hj
    rw [applyCut_size]
    exact hs.getD_size (hs.1 ▸ hj)

theorem updateLeaf_getD (prep : Prepared H) (vertex : RankMap n) (size : Option Nat)
    {rank l : Nat} {v : Fin n} (hV : vertex rank = some v) (s : AreaState n) (hl : l < layerCount size)
    (hs : s.HasShape (layerCount size) prep.offsets.total) :
    (updateLeaf prep vertex size rank s).out.getD l #[] =
      (applyLeaf prep (s.getD l #[]) rank v (size.isNone || l == 0)).out := by
  let upd := updateLeafLayer prep rank v size
  let earlier := (runLayers upd l s).out
  have hShape : earlier.HasShape (layerCount size) prep.offsets.total :=
    runLayers_preserves upd _ (fun st j h => updateLeafLayer_shape prep rank v size st j h) s hs l
  have hBefore : earlier.getD l #[] = s.getD l #[] := by
    simpa only [earlier, Nat.lt_irrefl, ite_false] using runLayers_slot upd (fun st j => st.getD j #[])
      (fun st _ _ h => updateLeafLayer_other prep rank v size st h) s l l
  simp only [updateLeaf, hV]
  change (runLayers upd (layerCount size) s).out.getD l #[] = _
  rw [runLayers_slot upd (fun st j => st.getD j #[]) (fun st _ _ h => updateLeafLayer_other prep rank v size st h) s _ _,
    if_pos hl]
  change (upd l earlier).out.getD l #[] = _
  rw [updateLeafLayer_self _ _ _ _ _ (hShape.1.symm ▸ hl), hBefore]

theorem updateLeafLayer_port_unchanged (prep : Prepared H) (rank : Nat) (vertex : Fin n) (size : Option Nat)
    (s : AreaState n) (j l : Nat) (p : Port H) (hl : l < layerCount size)
    (hs : s.HasShape (layerCount size) prep.offsets.total)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (hWithin : ∀ a, address prep.offsets p = some a → a < prep.offsets.total)
    (hAbsent : ∀ o ∈ prep.ports.leftPorts.getD rank [], o.port ≠ p) :
    getPort prep ((updateLeafLayer prep rank vertex size j s).out.getD l #[]) p = getPort prep (s.getD l #[]) p := by
  by_cases he : j = l
  · subst j
    rw [updateLeafLayer_self _ _ _ _ s (hs.1.symm ▸ hl)]
    cases hp : address prep.offsets p with
    | none => simp [getPort, hp]
    | some a =>
      have ha : a < (s.getD l #[]).size := (hs.getD_size hl).symm ▸ hWithin a hp
      exact applyLeaf_get_unchanged prep _ rank vertex _ hAddress p hp ha hAbsent
  · rw [updateLeafLayer_other prep rank vertex size s he]

theorem updateCutLayer_port_unchanged (B : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (s : AreaState n) (j l : Nat) (p : Port H)
    (hl : l < layerCount size) (hs : s.HasShape (layerCount size) prep.offsets.total)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (hWithin : ∀ a, address prep.offsets p = some a → a < prep.offsets.total)
    (hOther : p.cut ≠ r.cut ∨ ∀ y lo hi, (.query y lo hi, some p.id) ∉ r.runtime.records) :
    getPort prep ((updateCutLayer B prep r vertex vectors size j s).out.getD l #[]) p = getPort prep (s.getD l #[]) p := by
  by_cases he : j = l
  · subst j
    cases hActive : size.isSome && l == 0 with
    | true => simp [updateCutLayer, hActive]
    | false =>
      rw [updateCutLayer_self B prep r vertex vectors size s (hs.1.symm ▸ hl) hActive]
      cases hp : address prep.offsets p with
      | none => simp [getPort, hp]
      | some a =>
        have ha : a < (s.getD l #[]).size := (hs.getD_size hl).symm ▸ hWithin a hp
        exact applyCut_get_unchanged B prep r vertex vectors _ _ p hAddress hp ha hOther
  · rw [updateCutLayer_other B prep r vertex vectors size s he]

theorem runCutLayers_port_unchanged (B : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (s : AreaState n) (k l : Nat) (p : Port H)
    (hl : l < layerCount size) (hs : s.HasShape (layerCount size) prep.offsets.total)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (hWithin : ∀ a, address prep.offsets p = some a → a < prep.offsets.total)
    (hOther : p.cut ≠ r.cut ∨ ∀ y lo hi, (.query y lo hi, some p.id) ∉ r.runtime.records) :
    getPort prep ((runLayers (updateCutLayer B prep r vertex vectors size) k s).out.getD l #[]) p =
      getPort prep (s.getD l #[]) p := by
  exact (runLayers_preserves (updateCutLayer B prep r vertex vectors size)
    (fun st => st.HasShape (layerCount size) prep.offsets.total ∧
      getPort prep (st.getD l #[]) p = getPort prep (s.getD l #[]) p)
    (fun st j h => ⟨updateCutLayer_shape B prep r vertex vectors size st j h.1,
      (updateCutLayer_port_unchanged B prep r vertex vectors size st j l p hl h.1 hAddress hWithin hOther).trans h.2⟩)
    s ⟨hs, rfl⟩ k).2

theorem runLeafLayers_port_unchanged (prep : Prepared H) (rank : Nat) (vertex : Fin n) (size : Option Nat)
    (s : AreaState n) (k l : Nat) (p : Port H) (hl : l < layerCount size)
    (hs : s.HasShape (layerCount size) prep.offsets.total)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (hWithin : ∀ a, address prep.offsets p = some a → a < prep.offsets.total)
    (hAbsent : ∀ o ∈ prep.ports.leftPorts.getD rank [], o.port ≠ p) :
    getPort prep ((runLayers (updateLeafLayer prep rank vertex size) k s).out.getD l #[]) p =
      getPort prep (s.getD l #[]) p := by
  exact (runLayers_preserves (updateLeafLayer prep rank vertex size)
    (fun st => st.HasShape (layerCount size) prep.offsets.total ∧
      getPort prep (st.getD l #[]) p = getPort prep (s.getD l #[]) p)
    (fun st j h => ⟨updateLeafLayer_shape prep rank vertex size st j h.1,
      (updateLeafLayer_port_unchanged prep rank vertex size st j l p hl h.1 hAddress hWithin hAbsent).trans h.2⟩)
    s ⟨hs, rfl⟩ k).2

theorem updateCut_getD (B : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (s : AreaState n) {l : Nat} (hl : l < layerCount size)
    (hs : s.HasShape (layerCount size) prep.offsets.total) (hActive : (size.isSome && l == 0) = false)
    (hr : r ∈ prep.runs) (hSame : ∀ u ∈ prep.runs, u.cut = r.cut → u = r) :
    let earlier := (runLayers (updateCutLayer B prep r vertex vectors size) l s).out
    (updateCut B prep (runCache prep).out vertex vectors size (DyadicCuts.base r.cut) r.cut.1.val s).out.getD l #[] =
      (applyCut B prep r vertex vectors (earlier.getD (if size.isNone then l else l - 1) #[]) (s.getD l #[])).out := by
  intro earlier
  let upd := updateCutLayer B prep r vertex vectors size
  have hShape : earlier.HasShape (layerCount size) prep.offsets.total :=
    runLayers_preserves upd _ (fun st j h => updateCutLayer_shape B prep r vertex vectors size st j h) s hs l
  have hBefore : earlier.getD l #[] = s.getD l #[] := by
    simpa only [earlier, Nat.lt_irrefl, ite_false] using runLayers_slot upd (fun st j => st.getD j #[])
      (fun st _ _ h => updateCutLayer_other B prep r vertex vectors size st h) s l l
  rw [updateCut_prepared B prep vertex vectors size r s hr hSame]
  change (runLayers upd (layerCount size) s).out.getD l #[] = _
  rw [runLayers_slot upd (fun st j => st.getD j #[])
      (fun st _ _ h => updateCutLayer_other B prep r vertex vectors size st h) s _ _, if_pos hl]
  change (upd l earlier).out.getD l #[] = _
  rw [updateCutLayer_self B prep r vertex vectors size _ (hShape.1.symm ▸ hl) hActive]
  rw [hBefore]

theorem updateCut_exact_zero (B : SupportBatch) (prep : Prepared H) (cache : Array (Option (Result H)))
    (vertex : RankMap n) (vectors : Fin n → Point) (k b height : Nat) (s : AreaState n) :
    (updateCut B prep cache vertex vectors (some k) b height s).out.getD 0 #[] = s.getD 0 #[] := by
  unfold updateCut
  split
  · rfl
  · rename_i r _
    change (runLayers (updateCutLayer B prep r vertex vectors (some k)) (layerCount (some k)) s).out.getD 0 #[] = _
    rw [runLayers_slot _ (fun st j => st.getD j #[])
      (fun st _ _ h => updateCutLayer_other B prep r vertex vectors (some k) st h) s _ _]
    split
    · rfl
    · rfl

theorem initial_port_none (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n) (vectors : Fin n → Point)
    (size : Option Nat) (j : Nat) (p : Port H) :
    getPort prep ((terrainPlan B prep vertex vectors size).out.initial.getD j #[]) p = none := by
  let st := (terrainPlan B prep vertex vectors size).out.initial
  change getPort prep (st.getD j #[]) p = none
  unfold getPort
  cases hp : address prep.offsets p with
  | none => rfl
  | some a =>
    change (st.getD j #[]).getD a none = none
    by_cases hj : j < st.size
    · rw [← Array.getElem_eq_getD (h := hj)]
      simp only [st, terrainPlan, Array.getElem_ofFn]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt hj)]

end ConvexLean.AreaRecurrence
