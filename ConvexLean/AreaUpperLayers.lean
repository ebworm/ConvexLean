import ConvexLean.AreaPreparedUpperCut
import ConvexLean.AreaLayerMemory
import ConvexLean.AreaPreparedBudget

/-! Traverse the original cut cache and score layers using the geometric query reader. -/
namespace ConvexLean.AreaRecurrence

open AreaBuckets (UpperHullBuilder)
open AreaTraversal (scheduledSlot scheduledSlot_base)
open Cost (Counted)
open CutSchedule.OfflineTimeTree (runCut)
open CutSchedule.SparseCutRuns (Port Result actual_run_mem run_mem)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (CutFamily CutIndex base)

noncomputable section

variable {n k H : ℕ} {G : OrderedGraph (Fin k)}
variable (F : CutFamily G H) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool)
variable (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (size : Option Nat)

local notation "prep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)
local notation "commit" => applyPreparedUpperCutFrom F hG fallback test builder vertex rankVertex hVertex vectors geometry

def updateUpperCutLayerWithGraph (graph : CutSchedule.SparseLiveAssembly.Prepared H)
    (r : Result H) (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out)
    (j : ℕ) (states : AreaState n) : Counted (AreaState n) :=
  if size.isSome && j == 0 then ⟨states, 8⟩ else
    let source := if size.isNone then j else j - 1
    let next := applyPreparedUpperCutWithGraph F hG graph builder vertex rankVertex hVertex vectors geometry
      (states.getD source #[]) (states.getD j #[]) r hRuntime
    ⟨states.setIfInBounds j next.out, next.steps + 12⟩

def updateUpperCutLayer (r : Result H) (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out)
    (j : ℕ) (states : AreaState n) : Counted (AreaState n) :=
  updateUpperCutLayerWithGraph F hG builder vertex rankVertex hVertex vectors geometry size prep r hRuntime j states

local notation "layer" => updateUpperCutLayer F hG fallback test builder vertex rankVertex hVertex vectors geometry size

def updateUpperCutWithGraph (graph : CutSchedule.SparseLiveAssembly.Prepared H) (hGraph : graph = prep)
    (cache : Counted (Array (Option (Result H)))) (hCache : cache = runCache graph)
    (b height : ℕ) (states : AreaState n) : Counted (AreaState n) :=
  match h : cache.out.getD (scheduledSlot H b height) none with
  | none => ⟨states, 8⟩
  | some r =>
    have hIn : r ∈ (prep).runs := hGraph ▸ runCache_get_mem graph _ (hCache ▸ h)
    have hRuntime := (run_mem F.arrays |>.mp hIn).2
    let result := runLayers (updateUpperCutLayerWithGraph F hG builder vertex rankVertex hVertex vectors geometry size
      graph r hRuntime) (layerCount size) states
    ⟨result.out, result.steps + 12⟩

def updateUpperCut (cache : Counted (Array (Option (Result H)))) (hCache : cache = runCache prep)
    (b height : ℕ) (states : AreaState n) : Counted (AreaState n) :=
  updateUpperCutWithGraph F hG fallback test builder vertex rankVertex hVertex vectors geometry size prep rfl
    cache hCache b height states

local notation "upperUpdate" => updateUpperCut F hG fallback test builder vertex rankVertex hVertex vectors geometry size
  (runCache prep) rfl

theorem prepared_runCache_hit (cut : CutIndex H) :
    (runCache prep).out.getD (scheduledSlot H (base cut) cut.1.val) none = some (⟨cut, (runCut (F.arrays cut)).out⟩ : Result H) := by
  rw [scheduledSlot_base]
  apply runCache_hit prep _ (actual_run_mem hG fallback test cut)
  intro r hr he
  have hRuntime := (run_mem F.arrays |>.mp hr).2
  cases r with
  | mk i runtime =>
    change i = cut at he
    subst i
    change runtime = (runCut (F.arrays cut)).out at hRuntime
    subst runtime
    rfl

theorem updateUpperCut_prepared (cut : CutIndex H) (s : AreaState n) :
    let r : Result H := ⟨cut, (runCut (F.arrays cut)).out⟩
    upperUpdate (base cut) cut.1.val s =
      let result := runLayers (layer r rfl) (layerCount size) s
      ⟨result.out, result.steps + 12⟩ := by
  dsimp only [updateUpperCut, updateUpperCutWithGraph]
  have hit := prepared_runCache_hit F hG fallback test cut
  split
  · rename_i h
    rw [hit] at h
    contradiction
  · rename_i r h
    rw [hit] at h
    obtain rfl := Option.some.inj h
    rfl

theorem updateUpperCutLayer_other (r : Result H) (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out)
    (s : AreaState n) {j l : ℕ} (h : j ≠ l) : (layer r hRuntime j s).out.getD l #[] = s.getD l #[] := by
  unfold updateUpperCutLayer updateUpperCutLayerWithGraph
  split
  · rfl
  · exact getD_setLayer_other _ _ _ _ h

theorem updateUpperCutLayer_self (r : Result H) (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out)
    (s : AreaState n) {l : ℕ} (hl : l < s.size) (hActive : (size.isSome && l == 0) = false) :
    (layer r hRuntime l s).out.getD l #[] =
      (commit (s.getD (if size.isNone then l else l - 1) #[]) (s.getD l #[]) r hRuntime).out := by
  simp only [updateUpperCutLayer, updateUpperCutLayerWithGraph, hActive, Bool.false_eq_true, ite_false]
  exact getD_setLayer_self _ _ _ hl

theorem updateUpperCutLayer_shape (r : Result H) (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out)
    (s : AreaState n) (j : ℕ) (hs : s.HasShape (layerCount size) (prep).offsets.total) :
    (layer r hRuntime j s).out.HasShape (layerCount size) (prep).offsets.total := by
  unfold updateUpperCutLayer updateUpperCutLayerWithGraph
  split
  · exact hs
  · apply hs.setLayer
    intro hj
    change (commit (s.getD (if size.isNone then j else j - 1) #[]) (s.getD j #[]) r hRuntime).out.size = _
    rw [applyPreparedUpperCutFrom_size]
    exact hs.getD_size (hs.1 ▸ hj)

theorem updateUpperCut_shape (b height : ℕ) (s : AreaState n) (hs : s.HasShape (layerCount size) (prep).offsets.total) :
    (upperUpdate b height s).out.HasShape (layerCount size) (prep).offsets.total := by
  unfold updateUpperCut updateUpperCutWithGraph
  split
  · exact hs
  · apply runLayers_preserves _ _ _ _ hs
    intro st j hShape
    exact updateUpperCutLayer_shape F hG fallback test builder vertex rankVertex hVertex vectors geometry size _ _ st j hShape

theorem runUpperCutLayers_port_unchanged (r : Result H) (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out)
    (s : AreaState n) (num l : ℕ) (p : Port H) (hl : l < layerCount size)
    (hs : s.HasShape (layerCount size) (prep).offsets.total)
    (hOther : p.cut ≠ r.cut ∨ ∀ y lo hi, (.query y lo hi, some p.id) ∉ r.runtime.records) :
    getPort prep ((runLayers (layer r hRuntime) num s).out.getD l #[]) p = getPort prep (s.getD l #[]) p := by
  refine (runLayers_preserves (layer r hRuntime)
    (fun st => st.HasShape (layerCount size) (prep).offsets.total ∧
      getPort prep (st.getD l #[]) p = getPort prep (s.getD l #[]) p) ?_ s ⟨hs, rfl⟩ num).2
  intro st j h
  refine ⟨updateUpperCutLayer_shape F hG fallback test builder vertex rankVertex hVertex vectors geometry size r hRuntime st j h.1, ?_⟩
  rw [← h.2]
  by_cases he : j = l
  · subst j
    cases hActive : size.isSome && l == 0 with
    | true => simp [updateUpperCutLayer, updateUpperCutLayerWithGraph, hActive]
    | false =>
      rw [updateUpperCutLayer_self F hG fallback test builder vertex rankVertex hVertex vectors geometry size r hRuntime st
        (h.1.1.symm ▸ hl) hActive]
      cases hp : address (prep).offsets p with
      | none => simp [getPort, hp]
      | some a =>
        have ha : a < (st.getD l #[]).size := (h.1.getD_size hl).symm ▸ prepared_address_within F hG fallback test _ a hp
        exact applyPreparedUpperCutFrom_unchanged F hG fallback test builder vertex rankVertex hVertex vectors geometry
          _ _ r hRuntime p hp ha hOther
  · rw [updateUpperCutLayer_other F hG fallback test builder vertex rankVertex hVertex vectors geometry size r hRuntime st he]

theorem updateUpperCut_getD (cut : CutIndex H) (s : AreaState n) {l : ℕ} (hl : l < layerCount size)
    (hs : s.HasShape (layerCount size) (prep).offsets.total) (hActive : (size.isSome && l == 0) = false) :
    let r : Result H := ⟨cut, (runCut (F.arrays cut)).out⟩
    let earlier := (runLayers (layer r rfl) l s).out
    (upperUpdate (base cut) cut.1.val s).out.getD l #[] =
      (commit (earlier.getD (if size.isNone then l else l - 1) #[]) (s.getD l #[]) r rfl).out := by
  intro r earlier
  let upd := layer r rfl
  have hOther (st : AreaState n) (j i : ℕ) (h : j ≠ i) :=
    updateUpperCutLayer_other F hG fallback test builder vertex rankVertex hVertex vectors geometry size r rfl st h
  have hShape : earlier.HasShape (layerCount size) (prep).offsets.total :=
    runLayers_preserves upd _
      (fun st j h => updateUpperCutLayer_shape F hG fallback test builder vertex rankVertex hVertex vectors geometry size r rfl st j h) s hs l
  have hBefore : earlier.getD l #[] = s.getD l #[] := by
    simpa only [earlier, Nat.lt_irrefl, ite_false] using runLayers_slot upd (fun st j => st.getD j #[]) hOther s l l
  rw [updateUpperCut_prepared F hG fallback test builder vertex rankVertex hVertex vectors geometry size cut s]
  change (runLayers upd (layerCount size) s).out.getD l #[] = _
  rw [runLayers_slot upd (fun st j => st.getD j #[]) hOther s _ _, ite_eq_left hl]
  change (upd l earlier).out.getD l #[] = _
  rw [updateUpperCutLayer_self F hG fallback test builder vertex rankVertex hVertex vectors geometry size r rfl earlier
    (hShape.1.symm ▸ hl) hActive, hBefore]

theorem updateUpperCut_exact_zero (t b height : ℕ) (s : AreaState n) :
    (updateUpperCut F hG fallback test builder vertex rankVertex hVertex vectors geometry (some t)
      (runCache prep) rfl b height s).out.getD 0 #[] = s.getD 0 #[] := by
  unfold updateUpperCut updateUpperCutWithGraph
  split
  · rfl
  · rename_i r h
    let upd := updateUpperCutLayer F hG fallback test builder vertex rankVertex hVertex vectors geometry (some t) r
      ((run_mem F.arrays |>.mp (runCache_get_mem prep _ h)).2)
    change (runLayers upd (layerCount (some t)) s).out.getD 0 #[] = _
    rw [runLayers_slot upd (fun st j => st.getD j #[])
      (fun st _ _ hNe => updateUpperCutLayer_other F hG fallback test builder vertex rankVertex hVertex vectors geometry
        (some t) r _ st hNe) s _ _]
    split <;> rfl

abbrev upperCutFee := cutFeeWithFactor (builder.factor + 500070) prep size

theorem updateUpperCut_prepared_steps (cut : CutIndex H) (s : AreaState n) :
    (upperUpdate (base cut) cut.1.val s).steps ≤ upperCutFee F hG fallback test builder size (base cut) cut.1.val := by
  let r : Result H := ⟨cut, (runCut (F.arrays cut)).out⟩
  let bound := (8 * (builder.factor + 500070) + 2400) * ((2 ^ (cut.1.val + 3) + 1) * (cut.1.val + 4) ^ 3) + 4 * r.runtime.store.size
  have hLayer (j : ℕ) (st : AreaState n) : (layer r rfl j st).steps ≤ bound + 12 := by
    unfold updateUpperCutLayer updateUpperCutLayerWithGraph
    split
    · change 8 ≤ bound + 12
      omega
    · exact Nat.add_le_add_right (applyPreparedUpperCut_steps F hG fallback test builder vertex rankVertex hVertex vectors
        geometry _ _ cut) 12
  rw [updateUpperCut_prepared F hG fallback test builder vertex rankVertex hVertex vectors geometry size cut s]
  simp only [upperCutFee, cutFeeWithFactor, prepared_runCache_hit F hG fallback test cut, Option.map_some, Option.getD_some]
  change (runLayers (layer r rfl) (layerCount size) s).steps + 12 ≤ layerCount size * (bound + 16) + 14
  have h := runLayers_steps (layer r rfl) (layerCount size) s (bound + 12) (fun j _ st => hLayer j st)
  simpa only [Nat.add_assoc] using Nat.add_le_add_right h 12

end
end ConvexLean.AreaRecurrence
