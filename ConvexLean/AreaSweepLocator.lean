import ConvexLean.AreaSweepDirectory

/-! Prepare a point-location directory and locate interior queries of a covered region. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open BalancedStatus (Balanced size)

noncomputable section

variable {n : ℕ}

structure SweepDirectory (n : ℕ) where
  rows : Array (BandSnapshot n)
  keys : Array ℝ

def prepareSweepDirectory (P : Input n) (bands : Fin n → SweepBand) : Counted (SweepDirectory n) :=
  let tape := prepareBandTape P bands
  ⟨⟨tape.out.toArray, (tape.out.map BandSnapshot.left).toArray⟩, tape.steps + 16 * tape.out.length + 8⟩

def SweepDirectory.locate (directory : SweepDirectory n) (bands : Fin n → SweepBand) (q : Point) : Counted (Option (Fin n)) :=
  let slab := readBandSnapshot directory.rows directory.keys q.1
  match slab.out with
  | none => ⟨none, slab.steps + 8⟩
  | some row =>
    let loc := locateSweepBand bands row.tree q
    ⟨loc.out, slab.steps + loc.steps + 8⟩

theorem prepareSweepDirectory_correct (P : Input n) (bands : Fin n → SweepBand) (region : Set Point)
    (hSep : ∀ u v, u ≠ v → Disjoint (bands u).openRegion (bands v).openRegion)
    (hCover : ∀ p ∈ interior region, ∃ i, p ∈ (bands i).closedRegion) {q : Point} (hq : q ∈ interior region) :
    ∃ i, ((prepareSweepDirectory P bands).out.locate bands q).out = some i ∧ q ∈ (bands i).closedRegion := by
  let cols := (prepareBandColumns bands).out
  let first := (cols.head?.map BandColumn.x).getD 0
  let tape := (prepareBandTape P bands).out
  obtain ⟨hValid, hKeys, _⟩ := prepareBandTape_verified P bands hSep
  obtain ⟨hColOrder, _, hEndpoints⟩ := prepareBandColumns_verified bands
  have hTapeOrder : tape.Pairwise fun a b => a.left < b.left := by
    have hMapped : (tape.map BandSnapshot.left).Pairwise (· < ·) := by
      rw [hKeys]
      exact List.pairwise_map.mpr hColOrder
    exact List.pairwise_map.mp hMapped
  have hSpans (i : ℕ) (a b : BandSnapshot n) (ha : tape[i]? = some a) (hb : tape[i + 1]? = some b) :
      a.right = b.left := by
    obtain ⟨_, _, _, haSpan⟩ := runBandColumns_span P bands cols (first - 1) .nil i a ha
    obtain ⟨after, hAt, hbLeft, _⟩ := runBandColumns_span P bands cols (first - 1) .nil (i + 1) b hb
    rw [hAt, Option.map_some, Option.getD_some] at haSpan
    exact haSpan.trans hbLeft
  obtain ⟨i, δ, hδ, hWin⟩ := sweepBand_symbolic_exists bands region hq hCover
  have hBefore : (bands i).left ≤ q.1 := by
    by_contra! hn
    let ε := min δ ((bands i).left - q.1)
    have hε : 0 < ε := lt_min hδ (sub_pos.mpr hn)
    have hsmall : ε / 2 < δ := (half_lt_self hε).trans_le (min_le_left _ _)
    have hGap : ε / 2 < (bands i).left - q.1 := (half_lt_self hε).trans_le (min_le_right _ _)
    have he := (hWin (ε / 2) (half_pos hε) hsmall).1.1
    change (bands i).left < q.1 + ε / 2 at he
    linarith
  have hAfter : q.1 < (bands i).right := by
    have he := (hWin (δ / 2) (half_pos hδ) (half_lt_self hδ)).1.2
    change q.1 + δ / 2 < (bands i).right at he
    linarith
  have hAt (x : ℝ) (hx : ∃ column ∈ cols, column.x = x) : ∃ row ∈ tape, row.left = x := by
    apply List.mem_map.mp
    change x ∈ tape.map BandSnapshot.left
    rw [hKeys]
    exact List.mem_map.mpr hx
  obtain ⟨L, hL, heL⟩ := hAt _ (hEndpoints i).1
  obtain ⟨R, hR, heR⟩ := hAt _ (hEndpoints i).2
  obtain ⟨row, hRow, hLookup, hLeft, hRight⟩ := readBandSnapshot_exact tape q.1 hTapeOrder hSpans
    ⟨L, hL, heL.trans_le hBefore⟩ ⟨R, hR, hAfter.trans_eq heR.symm⟩
  have hGood := hValid row hRow
  let ε := min δ (row.right - q.1)
  have hε : 0 < ε := lt_min hδ (sub_pos.mpr hRight)
  have ht : 0 < ε / 2 := half_pos hε
  have htOld : ε / 2 < δ := (half_lt_self hε).trans_le (min_le_left _ _)
  have htGap : ε / 2 < row.right - q.1 := (half_lt_self hε).trans_le (min_le_right _ _)
  have hActive := (hWin (ε / 2) ht htOld).1
  have hi : i ∈ row.tree.lines := by
    have hHere : row.left < (drift q (ε / 2)).1 := by change row.left < q.1 + ε / 2; linarith
    have hThere : (drift q (ε / 2)).1 < row.right := by change q.1 + ε / 2 < row.right; linarith
    exact (hGood.active i _ hHere hThere).mpr hActive
  obtain ⟨answer, hAnswer, hBelongs⟩ := locateSweepBand_symbolic bands row.tree q hGood.balanced hSep
    (sweepMidpoint_in hGood.positive) ⟨hLeft, hRight⟩ hGood.ordered
    (fun v hv z hz hn => (hGood.active v z hz hn).mp hv) ⟨i, hi, δ, hδ, hWin⟩
  refine ⟨answer, ?_, hBelongs⟩
  change ((⟨tape.toArray, (tape.map BandSnapshot.left).toArray⟩ : SweepDirectory n).locate bands q).out = _
  simp only [SweepDirectory.locate, hLookup, hAnswer]

theorem prepareSweepDirectory_steps (P : Input n) (bands : Fin n → SweepBand)
    (hSep : ∀ u v, u ≠ v → Disjoint (bands u).openRegion (bands v).openRegion) :
    let d := prepareSweepDirectory P bands
    d.out.rows.size = d.out.keys.size ∧ d.out.keys.size ≤ 2 * n ∧
      d.steps ≤ 104 * ((2 * n).log2 + 2) * max 1 (2 * n) + (2 * n) * (640 * n.log2 + 412) + 200 * n + 36 := by
  obtain ⟨_, hKeys, hTape⟩ := prepareBandTape_verified P bands hSep
  obtain ⟨hSize, _, _⟩ := prepareBandColumns_steps bands
  have hRows : (prepareBandTape P bands).out.length ≤ 2 * n := by
    have he := congrArg List.length hKeys
    simp only [List.length_map] at he
    exact he.trans_le hSize
  refine ⟨by simp [prepareSweepDirectory], by simpa [prepareSweepDirectory] using hRows, ?_⟩
  change (prepareBandTape P bands).steps + 16 * (prepareBandTape P bands).out.length + 8 ≤ _
  omega

private theorem log2_le_of_bound {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases he : a = 0
  · simp [he]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero he).trans_le h).ne').mpr ((Nat.log2_self_le he).trans h)

theorem prepareSweepDirectory_query_steps (P : Input n) (bands : Fin n → SweepBand)
    (hSep : ∀ u v, u ≠ v → Disjoint (bands u).openRegion (bands v).openRegion) (q : Point) :
    ((prepareSweepDirectory P bands).out.locate bands q).steps ≤ 16 * (2 * n).log2 + 176 * n.log2 + 144 := by
  let directory := (prepareSweepDirectory P bands).out
  let slab := readBandSnapshot directory.rows directory.keys q.1
  have hSize : directory.keys.size ≤ 2 * n := (prepareSweepDirectory_steps P bands hSep).2.1
  have hRead : slab.steps ≤ 16 * (2 * n).log2 + 24 :=
    (readBandSnapshot_steps directory.rows directory.keys q.1).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (log2_le_of_bound hSize)) _)
  change (match slab.out with
    | none => (⟨none, slab.steps + 8⟩ : Counted (Option (Fin n)))
    | some row => ⟨(locateSweepBand bands row.tree q).out, slab.steps + (locateSweepBand bands row.tree q).steps + 8⟩).steps ≤ _
  cases hSample : slab.out with
  | none =>
    change slab.steps + 8 ≤ _
    omega
  | some row =>
    have hIn : row ∈ (prepareBandTape P bands).out := by
      have hs : (readBandSnapshot directory.rows directory.keys q.1).out = some row := hSample
      by_cases hZero : (RayRank.probe directory.keys q.1).out = 0
      · simp [readBandSnapshot, hZero] at hs
      · simp only [readBandSnapshot, ite_eq_right hZero] at hs
        change (prepareBandTape P bands).out.toArray[((RayRank.probe directory.keys q.1).out - 1)]? = some row at hs
        rw [List.getElem?_toArray] at hs
        exact List.mem_of_getElem? hs
    have hValid := (prepareBandTape_verified P bands hSep).1 row hIn
    have hNoDup : row.tree.lines.Nodup := List.nodup_iff_pairwise_ne.mpr
      (hValid.ordered.imp fun hlt he => by subst_vars; exact (lt_irrefl _ hlt))
    have hCap : size row.tree ≤ n := by
      rw [hValid.balanced.size_eq, ← List.toFinset_card_of_nodup hNoDup]
      simpa using Finset.card_le_univ row.tree.lines.toFinset
    have hBand : (locateSweepBand bands row.tree q).steps ≤ 176 * n.log2 + 112 :=
      (locateSweepBand_steps bands row.tree q hValid.balanced).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (log2_le_of_bound hCap)) _)
    change slab.steps + (locateSweepBand bands row.tree q).steps + 8 ≤ _
    omega

end
end ConvexLean.AreaEnvelope
