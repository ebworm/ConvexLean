import ConvexLean.PoolIntervals
import ConvexLean.FiniteMarkCount

/-! The fast finite-mark selector on any family of increasing chains.
The packing bound depends on the points used by the family, while the
selector receives the already sorted slopes of the ambient input. -/

noncomputable section
namespace ConvexLean.CrossingBound

open ChainReplacement (Edge Feasible key)
open Cost (Counted)
open IntervalEndpoints
open StartWindows (Mark RoundChoice)

variable {n m : ℕ} {P : Input n}

/-- A set containing the endpoints of the edge lists and of each chain. -/
structure ChainFamily.OnSupport (F : ChainFamily P m) (support : Finset (Fin n)) : Prop where
  first_mem : ∀ i, F.first i ∈ support
  last_mem : ∀ i, F.last i ∈ support
  source_mem : ∀ i e, e ∈ F.edges i → e.1 ∈ support
  target_mem : ∀ i e, e ∈ F.edges i → e.2 ∈ support

private def supportLabels (support : Finset (Fin n)) : Fin support.card ≃ ↥support :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe support)).symm

private def supportInput (P : Input n) (support : Finset (Fin n)) : Input support.card where
  pt j := P.pt (supportLabels support j).val
  distinct := P.distinct.comp (Subtype.val_injective.comp (supportLabels support).injective)

private def supportIndex (support : Finset (Fin n)) (fallback : Fin support.card) (v : Fin n) :
    Fin support.card :=
  if hv : v ∈ support then (supportLabels support).symm ⟨v, hv⟩ else fallback

private theorem supportIndex_label {support : Finset (Fin n)} (fallback : Fin support.card)
    {v : Fin n} (hv : v ∈ support) : (supportLabels support (supportIndex support fallback v)).val = v := by
  simp [supportIndex, hv]

private def supportedFamily {F : ChainFamily P m} {support : Finset (Fin n)}
    (hSupport : F.OnSupport support) (fallback : Fin support.card) :
    ChainFamily (supportInput P support) m where
  first i := supportIndex support fallback (F.first i)
  last i := supportIndex support fallback (F.last i)
  edges i := (F.edges i).map (StartWindows.mapEdge (supportIndex support fallback))
  increasing i := by
    have hAllowed : Feasible P support (F.first i) ⊥ (F.last i) (F.edges i) :=
      ⟨F.increasing i, hSupport.first_mem i, hSupport.target_mem i, fun e _ => by simp [key]⟩
    exact (StartWindows.map_feasible (B := Finset.univ) (supportIndex support fallback)
      (fun _ hv => congrArg P.pt (supportIndex_label fallback hv)) (fun _ _ => Finset.mem_univ _) hAllowed).chain

private theorem supportedFamily_hits {F : ChainFamily P m} {support : Finset (Fin n)}
    (hSupport : F.OnSupport support) (fallback : Fin support.card)
    {i : Fin m} {p : Fin support.card} {s : ℝ}
    (h : (supportedFamily hSupport fallback).Hit i p s) : F.Hit i (supportLabels support p).val s := by
  obtain ⟨u, v, ⟨hu, hv⟩, hlo, hhi⟩ := h
  let label (j : Fin support.card) := (supportLabels support j).val
  have hLift (e : Edge support.card) (he : e ∈ (supportedFamily hSupport fallback).edges i) :
      StartWindows.mapEdge label e ∈ F.edges i := by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    simpa [StartWindows.mapEdge, label, supportIndex_label fallback (hSupport.source_mem i f hf),
      supportIndex_label fallback (hSupport.target_mem i f hf)] using hf
  refine ⟨label u, label v, ⟨hLift _ hu, hLift _ hv⟩, ?_, ?_⟩
  · simpa [Directions.edgeSlope, supportInput, label] using hlo
  · simpa [Directions.edgeSlope, supportInput, label] using hhi

private theorem supportPacking (F : ChainFamily P m) (support : Finset (Fin n))
    (hSupport : F.OnSupport support) (hm : 0 < m) (hh : 3 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    {cap : ℕ} (hCap : 5832 * phi support.card h ≤ (cap : ℝ)) :
    HittingPasses.Packing (fun mark : Mark n => F.cover mark.point mark.slope)
      (StartWindows.globalMarks P) Finset.univ cap := by
  let fallback : Fin support.card := (supportLabels support).symm ⟨F.first ⟨0, hm⟩, hSupport.first_mem ⟨0, hm⟩⟩
  let G := supportedFamily hSupport fallback
  have hX : Function.Injective (fun i => ((supportInput P support).pt i).1) :=
    hx.comp (Subtype.val_injective.comp (supportLabels support).injective)
  have hLen : ∀ i, (G.edges i).length = h := by
    intro i
    simpa [G, supportedFamily] using hLength i
  intro live hLive hNonempty
  obtain ⟨⟨p, s⟩, _, hCount⟩ :=
    G.packing_for_subfamilies hh hX hLen hCap Finset.univ live hLive hNonempty
  let covered := live ∩ G.cover p s
  change live.card ≤ cap * covered.card at hCount
  have hCovered : covered.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hCount
    simpa using (Finset.card_pos.mpr hNonempty).not_ge (show live.card ≤ 0 by simpa using hCount)
  have hHits (i : Fin m) (hi : i ∈ covered) : F.Hit i (supportLabels support p).val s :=
    supportedFamily_hits hSupport fallback (G.mem_cover.mp (Finset.mem_inter.mp hi).2)
  obtain ⟨cut, hCut, hRefine⟩ := StartWindows.refine_to_global_gap F hCovered hHits
  let mark : Mark n := ⟨(supportLabels support p).val, cut⟩
  have hSub : covered ⊆ live ∩ F.cover mark.point mark.slope := fun i hi =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, F.mem_cover.mpr (hRefine i hi)⟩
  exact ⟨mark, (StartWindows.globalMarks_mem _ _).mpr hCut,
    hCount.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hSub))⟩

private def rows (F : ChainFamily P m) : List (RoundChoice n) :=
  List.ofFn fun i => ⟨⟨F.first i, 0⟩, ⟨F.last i, F.edges i⟩⟩

@[simp] private theorem rows_length (F : ChainFamily P m) : (rows F).length = m := by simp [rows]

private def rowIndex (F : ChainFamily P m) : Fin (rows F).length ≃ Fin m :=
  finCongr (rows_length F)

private theorem row_read (F : ChainFamily P m) (i : Fin (rows F).length) :
    (rows F)[i.val] = ⟨⟨F.first (rowIndex F i), 0⟩, ⟨F.last (rowIndex F i), F.edges (rowIndex F i)⟩⟩ := by
  have hIndex : (⟨i.val, by simpa using i.isLt⟩ : Fin m) = rowIndex F i := Fin.ext rfl
  simpa only [rows, List.getElem_ofFn] using
    congrArg (fun j => (⟨⟨F.first j, 0⟩, ⟨F.last j, F.edges j⟩⟩ : RoundChoice n)) hIndex

private def rowFamily (F : ChainFamily P m) : ChainFamily P (rows F).length where
  first i := F.first (rowIndex F i)
  last i := F.last (rowIndex F i)
  edges i := F.edges (rowIndex F i)
  increasing i := F.increasing (rowIndex F i)

private theorem rowFamily_support (F : ChainFamily P m) (support : Finset (Fin n))
    (hSupport : F.OnSupport support) : (rowFamily F).OnSupport support where
  first_mem i := hSupport.first_mem (rowIndex F i)
  last_mem i := hSupport.last_mem (rowIndex F i)
  source_mem i e he := hSupport.source_mem (rowIndex F i) e he
  target_mem i e he := hSupport.target_mem (rowIndex F i) e he

private theorem row_covers (F : ChainFamily P m) (mark : Mark n) :
    covers (poolIntervals P (rows F)).out mark =
      (rowFamily F).cover mark.point mark.slope := by
  have hPaths (i : Fin (rows F).length) : ∃ a b, Scan.Path a b (rows F)[i.val].chosen.edges := by
    rw [row_read]
    exact ⟨F.first _, F.last _, (F.increasing _).path⟩
  ext i
  rw [poolIntervals_covers P (rows F) hPaths, StartWindows.mem_occurrenceHits, row_read, (rowFamily F).mem_cover]
  exact StartWindows.hitsInternal_iff_incident (F.increasing (rowIndex F i)) mark

/-- A single counted pass emits the turn intervals, then reuses the sweep
that scans endpoints in decreasing coverage thresholds. Converting chain
references to the shared emitter's rows takes constant work per chain. -/
def ChainFamily.selectFast (F : ChainFamily P m) (sorted : Array ℝ) : Counted (List (Mark n)) :=
  let intervals := poolIntervals P (rows F)
  let selected := fastSelect sorted intervals.out
  ⟨selected.out, 24 * m + intervals.steps + selected.steps + 8⟩

/-- Lemma 7.1, with the endpoint count and all logarithmic charges explicit. -/
theorem ChainFamily.selectFast_verified (F : ChainFamily P m) (support : Finset (Fin n))
    (hSupport : F.OnSupport support) (hm : 0 < m) (hh : 3 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    (sorted : Array ℝ) (hSorted : sorted = RayRank.sortedMarks (pairSlopes P))
    {cap : ℕ} (hCap : 5832 * phi support.card h ≤ (cap : ℝ)) :
    let run := F.selectFast sorted
    (∀ mark ∈ run.out, GapMidpoint (pairSlopes P) mark.slope) ∧
    (∀ i, ∃ mark ∈ run.out, F.Hit i mark.point mark.slope) ∧
    run.out.length ≤ 2 * cap * (m.log2 + 1) ∧
    ∃ E ≤ 2 * (h * m),
      run.steps ≤ (120 * (E.log2 + 2)) * max 1 E +
        (24 * ((pairSlopes P).card.log2 + 1) + 108) * E +
        (80 * E + 36) * (m.log2 + 1) + (28 * h + 104) * m + 84 := by
  subst sorted
  let pool := rows F
  let G := rowFamily F
  let intervals := poolIntervals P pool
  have hChains (i : Fin pool.length) : ∃ a b, ChainReplacement.Increasing P a b pool[i.val].chosen.edges := by
    rw [show pool[i.val] = _ from row_read F i]
    exact ⟨F.first _, F.last _, F.increasing _⟩
  obtain ⟨hWell, hSlopes⟩ := poolIntervals_wellFormed P pool hChains
  have hGLength (i : Fin pool.length) : (G.edges i).length = h := hLength _
  have hPack : HittingPasses.Packing (covers intervals.out) (StartWindows.globalMarks P) Finset.univ cap := by
    rw [funext (row_covers F)]
    exact supportPacking G support (rowFamily_support F support hSupport)
      (by simpa [pool] using hm) hh hx hGLength hCap
  have hHit (i : Fin pool.length) :
      ∃ mark ∈ StartWindows.globalMarks P, i ∈ covers intervals.out mark := by
    obtain ⟨p, t, hGap, hHit⟩ := G.some_gap_hit (i := i) (by rw [hGLength]; omega)
    refine ⟨⟨p, t⟩, (StartWindows.globalMarks_mem _ _).mpr hGap, ?_⟩
    rw [row_covers F]
    exact hHit
  obtain ⟨hValid, hSelected, hCount, hPrice⟩ := fastSelect_verified hWell (pairSlopes P) hSlopes hPack hHit
  have hLen (c : RoundChoice n) (hc : c ∈ pool) : c.chosen.edges.length ≤ h := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [show pool[j] = _ from row_read F ⟨j, hj⟩]
    exact (hLength _).le
  obtain ⟨hIntLen, hIntCost⟩ := poolIntervals_cost P h pool hLen
  refine ⟨hValid, ?_, by simpa [pool, ChainFamily.selectFast] using hCount,
    2 * intervals.out.length, Nat.mul_le_mul_left _ (by simpa [pool] using hIntLen), ?_⟩
  · intro i
    obtain ⟨mark, hMem, hFound⟩ := hSelected ((rowIndex F).symm i)
    rw [row_covers F] at hFound
    have hit := G.mem_cover.mp hFound
    change F.Hit (rowIndex F ((rowIndex F).symm i)) mark.point mark.slope at hit
    exact ⟨mark, hMem, by simpa using hit⟩
  · simp only [pool, rows_length] at hIntCost hPrice
    change 24 * m + intervals.steps + (fastSelect _ intervals.out).steps + 8 ≤ _
    simp only [intervals, pool, Nat.add_mul] at hIntCost hPrice ⊢
    omega

private theorem log_le_exponent {x k : ℕ} (h : x ≤ 2^k) : x.log2 ≤ k := by
  by_cases hx : x = 0
  · simp [hx]
  · have hLog := (Nat.le_log2 (Nat.two_pow_pos k).ne').mpr ((Nat.log2_self_le hx).trans h)
    simpa only [Nat.log2_two_pow] using hLog

private theorem fastSelector_rate {n m h E s degree : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hh : 0 < h) (hSize : h ≤ n) (hPolynomial : m ≤ n^degree)
    (hEvents : E ≤ 2 * (h * m)) (hSlopes : s ≤ n^2) :
    (120 * (E.log2 + 2)) * max 1 E + (24 * (s.log2 + 1) + 108) * E +
      (80 * E + 36) * (m.log2 + 1) + (28 * h + 104) * m + 84 ≤
      1000 * ((degree + 4) * (n.log2 + 2)) * (h * m) := by
  let b := n.log2 + 1
  let L := (degree + 4) * (n.log2 + 2)
  let mass := h * m
  have hb : 0 < b := by simp [b]
  have hL : 1 ≤ L := Nat.mul_pos (by omega) (by omega)
  have hMass : 1 ≤ mass := Nat.mul_pos hh hm
  have hN : n ≤ 2^b := ((Nat.log2_lt hn.ne').mp (show n.log2 < b by simp [b])).le
  have hPow (r : ℕ) : n^r ≤ 2^(b*r) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hN r
  have hMPow : m ≤ 2^(b*degree) := hPolynomial.trans (hPow degree)
  have hTwo : 2 ≤ 2^b := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ b from hb)
  have hEPow : E ≤ 2^(b*(degree+2)) := calc
    E ≤ 2 * (h * m) := hEvents
    _ ≤ 2^b * (2^b * 2^(b*degree)) :=
      Nat.mul_le_mul hTwo (Nat.mul_le_mul (hSize.trans hN) hMPow)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hLogE : E.log2 + 2 ≤ L := by
    have hLog := log_le_exponent hEPow
    dsimp [L, b] at *
    simp only [Nat.add_mul, Nat.mul_add] at hLog ⊢
    rw [Nat.mul_comm n.log2 degree] at hLog
    omega
  have hLogM : m.log2 + 1 ≤ L := by
    have hLog := log_le_exponent hMPow
    dsimp [L, b] at *
    simp only [Nat.add_mul, Nat.mul_add] at hLog ⊢
    rw [Nat.mul_comm n.log2 degree] at hLog
    omega
  have hLogS : s.log2 + 1 ≤ L := by
    have hLog := log_le_exponent (hSlopes.trans (hPow 2))
    dsimp [L, b] at *
    simp only [Nat.add_mul, Nat.mul_add] at hLog ⊢
    omega
  have hA : (120 * (E.log2 + 2)) * max 1 E ≤ 240 * L * mass := calc
    _ ≤ (120 * L) * (2 * mass) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hLogE) (max_le (by omega) hEvents)
    _ = _ := by ring
  have hB : (24 * (s.log2 + 1) + 108) * E ≤ 264 * L * mass := calc
    _ ≤ (132 * L) * (2 * mass) :=
      Nat.mul_le_mul (by omega) hEvents
    _ = _ := by ring
  have hC : (80 * E + 36) * (m.log2 + 1) ≤ 196 * L * mass := calc
    _ ≤ (196 * mass) * L := Nat.mul_le_mul (by omega) hLogM
    _ = _ := by ring
  have hD : (28 * h + 104) * m + 84 ≤ 216 * L * mass := calc
    _ ≤ 216 * mass := by
      have hM : m ≤ mass := by
        simpa [mass] using Nat.mul_le_mul_right m (show 1 ≤ h from hh)
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    _ ≤ _ := by
      convert Nat.mul_le_mul_right (216 * mass) hL using 1 <;> ring
  have hTotal := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB) hC) hD
  have hSum : 240 * L * mass + 264 * L * mass + 196 * L * mass + 216 * L * mass =
      916 * (L * mass) := by ring
  rw [hSum] at hTotal
  refine hTotal.trans ?_
  change 916 * (L * mass) ≤ (1000 * L) * mass
  calc
    _ ≤ 1000 * (L * mass) := Nat.mul_le_mul_right (L * mass) (by decide : (916 : ℕ) ≤ 1000)
    _ = _ := by ring

/-- With a fixed polynomial bound on the list of chain occurrences, the
selector uses at most a constant times `m * h * log(n+2)` RAM steps. Its
number of marks is at most a constant times the paper's packing factor
on the support, multiplied by `log(2*m)`. -/
theorem ChainFamily.selectFast_paper (F : ChainFamily P m) (support : Finset (Fin n))
    (hSupport : F.OnSupport support) (hm : 0 < m) (hh : 3 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    (sorted : Array ℝ) (hSorted : sorted = RayRank.sortedMarks (pairSlopes P))
    (degree : ℕ) (hPolynomial : m ≤ n^degree) :
    let run := F.selectFast sorted
    (∀ mark ∈ run.out, GapMidpoint (pairSlopes P) mark.slope) ∧
    (∀ i, ∃ mark ∈ run.out, F.Hit i mark.point mark.slope) ∧
    (run.out.length : ℝ) ≤ 11666 * phi support.card h * (m.log2 + 1 : ℕ) ∧
    run.steps ≤ 1000 * ((degree + 4) * (n.log2 + 2)) * (h * m) := by
  let i : Fin m := ⟨0, hm⟩
  let j : Fin support.card := (supportLabels support).symm ⟨F.first i, hSupport.first_mem i⟩
  let G := supportedFamily hSupport j
  have hhSupport : h ≤ support.card := by
    have hSmall := G.length_lt_input i
    exact (show h < support.card by simpa [G, supportedFamily, hLength] using hSmall).le
  have hn : 0 < n := Nat.zero_lt_of_lt (F.first i).isLt
  have hLen : h ≤ n := by
    have hSmall := F.length_lt_input i
    rw [hLength] at hSmall
    exact hSmall.le
  have hhR : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hRatio : 1 ≤ (support.card : ℝ) / h := by
    rw [le_div_iff₀ hhR, one_mul]
    exact_mod_cast hhSupport
  have hRoot : 1 ≤ Real.sqrt (((support.card : ℝ) / h) ^ 3) := by
    refine (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hRatio 3
  have hPhi : 1 ≤ phi support.card h := by
    unfold phi
    exact hRoot.trans (le_add_of_nonneg_right (by positivity))
  let cap := Nat.ceil (5832 * phi support.card h)
  obtain ⟨hValid, hHits, hMarks, E, hEvents, hCost⟩ :=
    F.selectFast_verified support hSupport hm hh hx hLength sorted hSorted (Nat.le_ceil _)
  change (F.selectFast sorted).out.length ≤ 2 * cap * (m.log2 + 1) at hMarks
  have hCap : (cap : ℝ) ≤ 5833 * phi support.card h :=
    (Nat.ceil_lt_add_one (show 0 ≤ 5832 * phi support.card h by linarith)).le.trans (by linarith)
  refine ⟨hValid, hHits, ?_, hCost.trans (fastSelector_rate hn hm (by omega) hLen hPolynomial hEvents
    (pairSlopes_card_le P))⟩
  calc
    _ ≤ (2 * (cap : ℝ)) * (m.log2 + 1 : ℕ) := by exact_mod_cast hMarks
    _ ≤ (2 * (5833 * phi support.card h)) * (m.log2 + 1 : ℕ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCap (by norm_num)) (by positivity)
    _ = _ := by ring

end ConvexLean.CrossingBound
