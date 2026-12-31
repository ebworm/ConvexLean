import ConvexLean.AreaSweepSchedule

/-! Build persistent band snapshots by walking the sorted endpoint columns once. -/
namespace ConvexLean.AreaEnvelope

open BalancedStatus (Balanced)
open Cost (Counted)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ}

structure BandSnapshot (n : ℕ) where
  left : ℝ
  right : ℝ
  tree : Tree n

structure BandSnapshot.Valid (P : Input n) (bands : Fin n → SweepBand) (row : BandSnapshot n) : Prop where
  positive : row.left < row.right
  balanced : Balanced P row.tree
  ordered : SweepOrder bands (sweepMidpoint row.left row.right) row.tree
  active : ∀ v x, row.left < x → x < row.right → (v ∈ row.tree.lines ↔ (bands v).active x)

private def nextColumnX (column : BandColumn n) (later : List (BandColumn n)) : ℝ :=
  (later.head?.map BandColumn.x).getD (column.x + 1)

def runBandColumns (P : Input n) (bands : Fin n → SweepBand) : ℝ → Tree n → List (BandColumn n) →
    Counted (List (BandSnapshot n))
  | _, _, [] => ⟨[], 4⟩
  | prev, tree, current :: next =>
    let stop := nextColumnX current next
    let here := advanceBandColumn P bands prev stop current tree
    let rest := runBandColumns P bands current.x here.out next
    ⟨⟨current.x, stop, here.out⟩ :: rest.out, here.steps + rest.steps + 12⟩

private def HasBandEndpoint (bands : Fin n → SweepBand) (x : ℝ) : Prop :=
  ∃ i, x = (bands i).left ∨ x = (bands i).right

private def ColumnMatches (bands : Fin n → SweepBand) (column : BandColumn n) : Prop :=
  column.starts.Nodup ∧ column.ends.Nodup ∧ ∀ v,
    (v ∈ column.starts ↔ (bands v).left = column.x) ∧ (v ∈ column.ends ↔ (bands v).right = column.x)

private theorem active_anywhere_in_gap (band : SweepBand) {l r x : ℝ} (hl : l < x) (hr : x < r)
    (hLeft : band.left ≤ l ∨ r ≤ band.left) (hRight : band.right ≤ l ∨ r ≤ band.right) :
    band.active x ↔ band.left ≤ l ∧ r ≤ band.right := by
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨hLeft.resolve_right (fun h => ha.not_ge (hr.le.trans h)),
      hRight.resolve_left (fun h => hb.not_ge (h.trans hl.le))⟩
  · rintro ⟨ha, hb⟩
    exact ⟨ha.trans_lt hl, hr.trans_le hb⟩

theorem runBandColumns_verified (P : Input n) (bands : Fin n → SweepBand)
    (cols : List (BandColumn n)) (prev : ℝ) (tree : Tree n)
    (hSep : ∀ u v, u ≠ v → Disjoint (bands u).openRegion (bands v).openRegion)
    (hCols : cols.Pairwise fun a b => a.x < b.x)
    (hMatch : ∀ col ∈ cols, ColumnMatches bands col)
    (hKnown : ∀ q, HasBandEndpoint bands q → q ≤ prev ∨ ∃ col ∈ cols, col.x = q)
    (hPrev : ∀ col ∈ cols.head?, prev < col.x) (hBal : Balanced P tree)
    (hOrder : ∀ col ∈ cols.head?, SweepOrder bands (sweepMidpoint prev col.x) tree)
    (hActive : ∀ col ∈ cols.head?, ∀ v, v ∈ tree.lines ↔ (bands v).active (sweepMidpoint prev col.x)) :
    let r := runBandColumns P bands prev tree cols
    (∀ row ∈ r.out, row.Valid P bands) ∧ r.out.map BandSnapshot.left = cols.map BandColumn.x ∧
      r.steps ≤ ((cols.map fun col => col.ends.length + col.starts.length).sum) * (640 * n.log2 + 412) + 32 * cols.length + 4 := by
  induction cols generalizing prev tree with
  | nil => simp [runBandColumns]
  | cons col later ih =>
    let stop := nextColumnX col later
    obtain ⟨hAfter, hTail⟩ := List.pairwise_cons.mp hCols
    have hBefore : prev < col.x := hPrev col (by simp)
    have hNext : col.x < stop := by
      cases later with
      | nil => change col.x < col.x + 1; linarith
      | cons next rest => exact hAfter next List.mem_cons_self
    have hLaterMin (c : BandColumn n) (hc : c ∈ later) : stop ≤ c.x := by
      cases later with
      | nil => simp at hc
      | cons next rest =>
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hTail).1 c hc).le
    have hGaps (q : ℝ) (hq : HasBandEndpoint bands q) :
        (q ≤ prev ∨ col.x ≤ q) ∧ (q ≤ col.x ∨ stop ≤ q) := by
      rcases hKnown q hq with hp | ⟨c, hc, rfl⟩
      · exact ⟨Or.inl hp, Or.inl (hp.trans hBefore.le)⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨Or.inr le_rfl, Or.inl le_rfl⟩
        · exact ⟨Or.inr (hAfter c hc).le, Or.inr (hLaterMin c hc)⟩
    have hGap (i : Fin n) :
        ((bands i).left ≤ prev ∨ col.x ≤ (bands i).left) ∧ ((bands i).right ≤ prev ∨ col.x ≤ (bands i).right) ∧
        ((bands i).left ≤ col.x ∨ stop ≤ (bands i).left) ∧ ((bands i).right ≤ col.x ∨ stop ≤ (bands i).right) := by
      have hL := hGaps (bands i).left ⟨i, Or.inl rfl⟩
      have hR := hGaps (bands i).right ⟨i, Or.inr rfl⟩
      exact ⟨hL.1, hR.1, hL.2, hR.2⟩
    obtain ⟨hNoStarts, hNoStops, hAt⟩ := hMatch col List.mem_cons_self
    let here := advanceBandColumn P bands prev stop col tree
    obtain ⟨hNow, hNowOrder, hNowActive, hCostNow⟩ := advanceBandColumn_verified P bands prev stop col tree hBefore hNext
      hSep hGap (fun v => (hAt v).2) (fun v => (hAt v).1) hNoStops hNoStarts hBal
      (hOrder col (by simp)) (hActive col (by simp))
    have hCurrent : (⟨col.x, stop, here.out⟩ : BandSnapshot n).Valid P bands := by
      refine ⟨hNext, hNow, hNowOrder, ?_⟩
      intro v x hx hy
      obtain ⟨_, _, hL, hR⟩ := hGap v
      obtain ⟨hmL, hmR⟩ := sweepMidpoint_in hNext
      exact (hNowActive v).trans ((active_anywhere_in_gap (bands v) hmL hmR hL hR).trans
        (active_anywhere_in_gap (bands v) hx hy hL hR).symm)
    have hShift (q : ℝ) (hq : HasBandEndpoint bands q) : q ≤ col.x ∨ ∃ c ∈ later, c.x = q := by
      rcases hKnown q hq with hp | ⟨c, hc, rfl⟩
      · exact Or.inl (hp.trans hBefore.le)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inl le_rfl
        · exact Or.inr ⟨c, hc, rfl⟩
    have hStop (c : BandColumn n) (hc : c ∈ later.head?) : c.x = stop := by
      have he := Option.mem_def.mp hc
      simp [nextColumnX, he, stop]
    let rest := runBandColumns P bands col.x here.out later
    obtain ⟨hRows, hKeys, hCostRest⟩ := ih col.x here.out hTail (fun c hc => hMatch c (List.mem_cons_of_mem _ hc)) hShift
      (fun c hc => (hStop c hc).symm ▸ hNext) hNow
      (fun c hc => (hStop c hc).symm ▸ hNowOrder) (fun c hc => (hStop c hc).symm ▸ hNowActive)
    refine ⟨?_, ?_, ?_⟩
    · intro row hRow
      rcases List.mem_cons.mp hRow with rfl | hm
      · exact hCurrent
      · exact hRows row hm
    · change col.x :: rest.out.map BandSnapshot.left = _
      rw [hKeys]
      rfl
    · change here.steps + rest.steps + 12 ≤ _
      change here.steps ≤ _ at hCostNow
      change rest.steps ≤ _ at hCostRest
      rw [Nat.add_mul] at hCostNow
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
      omega

theorem runBandColumns_span (P : Input n) (bands : Fin n → SweepBand)
    (cols : List (BandColumn n)) (prev : ℝ) (tree : Tree n) (i : ℕ) (row : BandSnapshot n)
    (hr : (runBandColumns P bands prev tree cols).out[i]? = some row) :
    ∃ col, cols[i]? = some col ∧ col.x = row.left ∧
      row.right = (cols[i + 1]?.map BandColumn.x).getD (row.left + 1) := by
  induction cols generalizing prev tree i with
  | nil => simp [runBandColumns] at hr
  | cons col later ih =>
    cases i with
    | zero =>
      simp only [runBandColumns, List.getElem?_cons_zero, Option.some.injEq] at hr
      subst row
      refine ⟨col, rfl, rfl, ?_⟩
      simp only [nextColumnX, List.getElem?_cons_succ, List.head?_eq_getElem?]
    | succ i =>
      simp only [runBandColumns, List.getElem?_cons_succ] at hr
      simpa only [List.getElem?_cons_succ, Nat.succ_add] using ih _ _ i hr

def prepareBandTape (P : Input n) (bands : Fin n → SweepBand) : Counted (List (BandSnapshot n)) :=
  let columns := prepareBandColumns bands
  let first := (columns.out.head?.map BandColumn.x).getD 0
  let tape := runBandColumns P bands (first - 1) .nil columns.out
  ⟨tape.out, columns.steps + tape.steps + 12⟩

theorem prepareBandTape_verified (P : Input n) (bands : Fin n → SweepBand)
    (hSep : ∀ u v, u ≠ v → Disjoint (bands u).openRegion (bands v).openRegion) :
    let columns := (prepareBandColumns bands).out
    let r := prepareBandTape P bands
    (∀ row ∈ r.out, row.Valid P bands) ∧ r.out.map BandSnapshot.left = columns.map BandColumn.x ∧
      r.steps ≤ 104 * ((2 * n).log2 + 2) * max 1 (2 * n) +
        (2 * n) * (640 * n.log2 + 412) + 168 * n + 28 := by
  let cols := prepareBandColumns bands
  let first := (cols.out.head?.map BandColumn.x).getD 0
  let tape := runBandColumns P bands (first - 1) .nil cols.out
  obtain ⟨hOrder, hMatch, hAll⟩ := prepareBandColumns_verified bands
  obtain ⟨hSize, hWork, hCols⟩ := prepareBandColumns_steps bands
  have hKnown (q : ℝ) (hq : HasBandEndpoint bands q) : q ≤ first - 1 ∨ ∃ col ∈ cols.out, col.x = q := by
    obtain ⟨i, he | he⟩ := hq
    · exact Or.inr (he.symm ▸ (hAll i).1)
    · exact Or.inr (he.symm ▸ (hAll i).2)
  have hFirst (col : BandColumn n) (hc : col ∈ cols.out.head?) : col.x = first := by
    have he : cols.out.head? = some col := Option.mem_def.mp hc
    simp [first, he]
  have hMinimum (col : BandColumn n) (hc : col ∈ cols.out.head?) (later : BandColumn n) (hl : later ∈ cols.out) :
      col.x ≤ later.x := by
    have hOrder' := hOrder
    change cols.out.Pairwise _ at hOrder'
    cases he : cols.out with
    | nil => simp [he] at hl
    | cons a as =>
      have hA : a = col := by simpa [he] using hc
      subst col
      rw [he] at hl hOrder'
      rcases List.mem_cons.mp hl with rfl | hl
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hOrder').1 later hl).le
  have hInitial (col : BandColumn n) (hc : col ∈ cols.out.head?) (v : Fin n) :
      v ∈ (MeetingTree.Tree.nil : Tree n).lines ↔ (bands v).active (sweepMidpoint (first - 1) col.x) := by
    obtain ⟨w, hw, hW⟩ := (hAll v).1
    have hBound : col.x ≤ (bands v).left := (hMinimum col hc w hw).trans_eq hW
    have hNear : sweepMidpoint (first - 1) col.x < col.x := by unfold sweepMidpoint; linarith [hFirst col hc]
    simp only [MeetingTree.Tree.lines, List.not_mem_nil, false_iff]
    exact fun h => h.1.not_ge (hNear.le.trans hBound)
  obtain ⟨hRows, hKeys, hTape⟩ := runBandColumns_verified P bands cols.out (first - 1) .nil hSep hOrder hMatch hKnown
    (fun col hc => by rw [hFirst col hc]; linarith) .nil
    (fun _ _ => by simp [SweepOrder, MeetingTree.Tree.lines]) hInitial
  refine ⟨hRows, hKeys, ?_⟩
  change cols.steps + tape.steps + 12 ≤ _
  change cols.steps ≤ _ at hCols
  change tape.steps ≤ _ at hTape
  change ((cols.out.map fun col => col.ends.length + col.starts.length).sum) = 2 * n at hWork
  rw [hWork] at hTape
  have hSize' : cols.out.length ≤ 2 * n := hSize
  omega

end
end ConvexLean.AreaEnvelope
