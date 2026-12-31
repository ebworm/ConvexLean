import ConvexLean.StartPoolFamily

/-! The packing factor for a window depends on the number of points in
    its materialized slice. A common slope in that slice can be refined to
    a gap midpoint of the full input without losing any of its hits. -/
noncomputable section
namespace ConvexLean.StartWindows

open ChainReplacement (Edge Feasible key)
open CrossingBound (ChainFamily GapMidpoint Incident pairSlopes edgeSlope_mem_pairSlopes)
open Directions (edgeSlope)

variable {n m : Nat} {P : Input n}

private def Slice.index (W : Slice n) (anchor : Fin W.count) (v : Fin n) : Fin W.count :=
  if hv : v ∈ W.points then W.project v hv else anchor

private theorem Slice.embed_index (W : Slice n) (anchor : Fin W.count) {v : Fin n} (hv : v ∈ W.points) :
    W.embed (W.index anchor v) = v := by simp [Slice.index, hv]

private theorem Slice.index_point (W : Slice n) (anchor : Fin W.count) {v : Fin n} (hv : v ∈ W.points) :
    (W.input P).pt (W.index anchor v) = P.pt v := by rw [W.input_point, W.embed_index anchor hv]

structure FitsSlice (F : ChainFamily P m) (W : Slice n) : Prop where
  first_mem : ∀ i, F.first i ∈ W.points
  last_mem : ∀ i, F.last i ∈ W.points
  source_mem : ∀ i e, e ∈ F.edges i → e.1 ∈ W.points
  target_mem : ∀ i e, e ∈ F.edges i → e.2 ∈ W.points

def sliceFamily {F : ChainFamily P m} {W : Slice n} (hFit : FitsSlice F W) (anchor : Fin W.count) :
    ChainFamily (W.input P) m where
  first i := W.index anchor (F.first i)
  last i := W.index anchor (F.last i)
  edges i := (F.edges i).map (mapEdge (W.index anchor))
  increasing i := by
    have hf : Feasible P W.points (F.first i) ⊥ (F.last i) (F.edges i) :=
      ⟨F.increasing i, hFit.first_mem i, hFit.target_mem i, fun e _ => by simp [key]⟩
    exact (map_feasible (B := Finset.univ) (W.index anchor)
      (fun _ hv => W.index_point anchor hv) (fun _ _ => Finset.mem_univ _) hf).chain

theorem sliceFamily_hits {F : ChainFamily P m} {W : Slice n} (hFit : FitsSlice F W) (anchor : Fin W.count)
    {i : Fin m} {p : Fin W.count} {t : ℝ} (h : (sliceFamily hFit anchor).Hit i p t) : F.Hit i (W.embed p) t := by
  obtain ⟨u, v, ⟨hu, hv⟩, hLo, hHi⟩ := h
  have hLift (e : Edge W.count) (he : e ∈ (sliceFamily hFit anchor).edges i) : mapEdge W.embed e ∈ F.edges i := by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    simpa [mapEdge, W.embed_index anchor (hFit.source_mem i f hf), W.embed_index anchor (hFit.target_mem i f hf)] using hf
  refine ⟨W.embed u, W.embed v, ⟨hLift _ hu, hLift _ hv⟩, ?_, ?_⟩
  · simpa [edgeSlope] using hLo
  · simpa [edgeSlope] using hHi

theorem refine_to_global_gap (F : ChainFamily P m) {A : Finset (Fin m)} (hA : A.Nonempty)
    {p : Fin n} {t : ℝ} (hHits : ∀ i ∈ A, F.Hit i p t) :
    ∃ cut, GapMidpoint (pairSlopes P) cut ∧ ∀ i ∈ A, F.Hit i p cut := by
  classical
  have h (i : ↥A) := hHits i.val i.property
  choose u v hv hlo hhi using h
  let ids : Finset ↥A := Finset.univ
  have hIds : ids.Nonempty := by
    obtain ⟨i, hi⟩ := hA
    exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩
  have hEndpoints (i : ↥A) (_ : i ∈ ids) : edgeSlope P (u i, p) ∈ pairSlopes P ∧
      edgeSlope P (p, v i) ∈ pairSlopes P := by
    have hU := (F.increasing i.val).rightward _ (hv i).1
    have hV := (F.increasing i.val).rightward _ (hv i).2
    exact ⟨edgeSlope_mem_pairSlopes fun he => hU.ne (congrArg (fun i => (P.pt i).1) he),
      edgeSlope_mem_pairSlopes fun he => hV.ne (congrArg (fun i => (P.pt i).1) he)⟩
  obtain ⟨cut, hCut, hCovers⟩ := CrossingBound.common_gap_midpoint hIds (pairSlopes P)
    (fun i => edgeSlope P (u i, p)) (fun i => edgeSlope P (p, v i)) hEndpoints
    (fun i _ j _ => (hlo i).trans (hhi j))
  refine ⟨cut, hCut, ?_⟩
  intro i hi
  let j : ↥A := ⟨i, hi⟩
  exact ⟨u j, v j, hv j, hCovers j (Finset.mem_univ j)⟩

theorem slice_packing {F : ChainFamily P m} {W : Slice n} (hFit : FitsSlice F W) (anchor : Fin W.count)
    {t cap : Nat} (hx : Function.Injective fun i => (P.pt i).1) (hT : 3 ≤ t)
    (hLength : ∀ i, (F.edges i).length = t) (hCap : 5832 * CrossingBound.phi W.count t ≤ (cap : ℝ))
    (initial : Finset (Fin m)) :
    HittingPasses.Packing (fun pair : Fin n × ℝ => F.cover pair.1 pair.2) (CrossingBound.finiteMarks P) initial cap := by
  intro alive hSub hAlive
  let G := sliceFamily hFit anchor
  have hLoc : ∀ i, (G.edges i).length = t := by intro i; simpa [G, sliceFamily] using hLength i
  obtain ⟨pair, _, hCount⟩ := G.packing_for_subfamilies hT (W.input_x_injective P hx) hLoc hCap initial alive hSub hAlive
  let covered := HittingPasses.covered (fun pair : Fin W.count × ℝ => G.cover pair.1 pair.2) alive pair
  have hCoverNonempty : covered.Nonempty := by
    by_contra hn
    have hz : covered.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    change alive.card ≤ cap * covered.card at hCount
    rw [hz, Nat.mul_zero] at hCount
    exact (Finset.card_pos.mpr hAlive).not_ge hCount
  have hCovered : ∀ i ∈ covered, F.Hit i (W.embed pair.1) pair.2 := by
    intro i hi
    exact sliceFamily_hits hFit anchor (G.mem_cover.mp (Finset.mem_inter.mp hi).2)
  obtain ⟨cut, hCut, hRefine⟩ := refine_to_global_gap F hCoverNonempty hCovered
  refine ⟨(W.embed pair.1, cut), CrossingBound.mem_finiteMarks.mpr hCut, ?_⟩
  have hm : covered ⊆ alive ∩ F.cover (W.embed pair.1) cut := fun i hi =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, F.mem_cover.mpr (hRefine i hi)⟩
  exact hCount.trans (Nat.mul_le_mul_left cap (Finset.card_le_card hm))

private theorem same_window {width : Nat} {u v : Fin n} (h : u.val / width = v.val / width) :
    window Fin.val width u = window Fin.val width v := by unfold window; rw [h]

theorem roundFamily_fits (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (current : List (Mark n)) (anchor : Mark n)
    (hBlock : ∀ mark ∈ current, block width mark = block width anchor) :
    FitsSlice (roundFamily hx width t hWidth current) (rankSlice width anchor.point) := by
  let pool := (roundPool P width t hWidth current).out
  let W := rankSlice width anchor.point
  have hFeasible (i : Fin pool.length) : Feasible P W.points pool[i.val].source.point
      pool[i.val].source.slope pool[i.val].chosen.endpoint pool[i.val].chosen.edges := by
    obtain ⟨hMark, _, hFit⟩ := roundPool_sound hx width t hWidth current (List.getElem_mem i.isLt)
    rw [rankSlice_points width anchor.point hWidth, ← same_window (hBlock _ hMark)]
    exact hFit
  exact ⟨fun i => (hFeasible i).start_mem, fun i => feasible_end_mem (hFeasible i),
    fun i _ hi => feasible_source_mem (hFeasible i) hi, fun i e hi => (hFeasible i).destinations e hi⟩

private theorem phi_width_mono {w w' t : ℝ} (hw : 0 ≤ w) (hle : w ≤ w') (ht : 0 < t) :
    CrossingBound.phi w t ≤ CrossingBound.phi w' t := by
  unfold CrossingBound.phi
  have hRatio : 0 ≤ w / t := div_nonneg hw ht.le
  refine add_le_add (Real.sqrt_le_sqrt ?_) ?_
  · gcongr
  · gcongr

def globalMarks (P : Input n) : List (Mark n) :=
  (CrossingBound.finiteMarks P).map fun (p, t) => ⟨p, t⟩

theorem globalMarks_mem (P : Input n) (mark : Mark n) :
    mark ∈ globalMarks P ↔ GapMidpoint (pairSlopes P) mark.slope := by
  cases mark with
  | mk p t =>
    constructor
    · intro hm
      obtain ⟨⟨q, s⟩, hs, he⟩ := List.mem_map.mp hm
      cases he
      exact CrossingBound.mem_finiteMarks.mp hs
    · intro hm
      exact List.mem_map.mpr ⟨(p, t), CrossingBound.mem_finiteMarks.mpr hm, rfl⟩

theorem roundPool_packing (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (hT : 3 ≤ t) (current : List (Mark n)) (anchor : Mark n)
    (hBlock : ∀ mark ∈ current, block width mark = block width anchor) {cap : Nat}
    (hCap : 5832 * CrossingBound.phi (2 * width : Nat) t ≤ (cap : ℝ)) :
    HittingPasses.Packing (occurrenceHits P (roundPool P width t hWidth current).out)
      (globalMarks P) Finset.univ cap := by
  let W := rankSlice width anchor.point
  let F := roundFamily hx width t hWidth current
  have hp : anchor.point ∈ W.points := by
    rw [rankSlice_points width anchor.point hWidth]
    exact mem_window_of_span Fin.val hWidth le_rfl (by omega)
  have hSize : W.count ≤ 2 * width := Nat.min_le_left _ _
  have ht : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hw : 5832 * CrossingBound.phi W.count t ≤ (cap : ℝ) :=
    (mul_le_mul_of_nonneg_left (phi_width_mono (by positivity) (by exact_mod_cast hSize) ht)
      (by positivity)).trans hCap
  have hPack := slice_packing (roundFamily_fits hx width t hWidth current anchor hBlock)
    (W.project anchor.point hp) hx hT (roundFamily_length hx width t hWidth current) hw Finset.univ
  intro alive hAlive hNonempty
  obtain ⟨⟨p, s⟩, hMark, hCover⟩ := hPack alive hAlive hNonempty
  let mark : Mark n := ⟨p, s⟩
  have hm : mark ∈ globalMarks P := List.mem_map.mpr ⟨(p, s), hMark, rfl⟩
  have hEq : F.cover p s = occurrenceHits P (roundPool P width t hWidth current).out mark := by
    ext i
    rw [F.mem_cover]
    exact roundFamily_hits hx width t hWidth current mark i
  refine ⟨mark, hm, ?_⟩
  change alive.card ≤ cap * (alive ∩ F.cover p s).card at hCover
  simpa only [HittingPasses.covered, hEq] using hCover

theorem window_reference_selection (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (hT : 3 ≤ t) (current : List (Mark n)) (anchor : Mark n)
    (hBlock : ∀ mark ∈ current, block width mark = block width anchor) {cap : Nat}
    (hCap : 5832 * CrossingBound.phi (2 * width : Nat) t ≤ (cap : ℝ)) :
    let pool := (roundPool P width t hWidth current).out
    let marks := coveredMarks P pool (globalMarks P)
    (∀ mark ∈ marks, GapMidpoint (pairSlopes P) mark.slope) ∧
    (∀ c ∈ pool, ∃ mark ∈ marks, HitsInternal P mark c.chosen.edges) ∧
      marks.length ≤ 2 * cap * (pool.length.log2 + 1) := by
  let pool := (roundPool P width t hWidth current).out
  let F := roundFamily hx width t hWidth current
  have hHit (c : RoundChoice n) (hc : c ∈ pool) : ∃ mark ∈ globalMarks P, HitsInternal P mark c.chosen.edges := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hc
    let id : Fin pool.length := ⟨i, hi⟩
    have hEnough : 2 ≤ (F.edges id).length := by
      rw [roundFamily_length hx width t hWidth current id]
      omega
    obtain ⟨p, s, hs, hh⟩ := F.some_gap_hit (i := id) hEnough
    let mark : Mark n := ⟨p, s⟩
    have hIn : id ∈ occurrenceHits P pool mark :=
      (roundFamily_hits hx width t hWidth current mark id).mp (F.mem_cover.mp hh)
    exact ⟨mark, (globalMarks_mem P mark).mpr hs,
      by simpa only [id, he] using (mem_occurrenceHits P pool mark id).mp hIn⟩
  obtain ⟨hMarks, hCoverage, hLength⟩ := coveredMarks_verified P pool (globalMarks P)
    (roundPool_packing hx width t hWidth hT current anchor hBlock hCap) hHit
  exact ⟨fun mark hm => (globalMarks_mem P mark).mp (hMarks mark hm), hCoverage, hLength⟩

end ConvexLean.StartWindows
