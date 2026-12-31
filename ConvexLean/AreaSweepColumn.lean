import ConvexLean.AreaSweepBatch

/-! Update the active-band tree across one endpoint column. -/
namespace ConvexLean.AreaEnvelope

open BalancedStatus (Balanced)
open Cost (Counted)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ}

structure BandColumn (n : ℕ) where
  x : ℝ
  ends : List (Fin n)
  starts : List (Fin n)

def sweepMidpoint (lo hi : ℝ) : ℝ := (lo + hi) / 2

theorem sweepMidpoint_in {lo hi : ℝ} (h : lo < hi) : lo < sweepMidpoint lo hi ∧ sweepMidpoint lo hi < hi := by
  unfold sweepMidpoint
  constructor <;> linarith

def advanceBandColumn (P : Input n) (bands : Fin n → SweepBand) (lo hi : ℝ) (column : BandColumn n)
    (tree : Tree n) : Counted (Tree n) :=
  let removed := removeSweepBands P bands (sweepMidpoint lo column.x) column.ends tree
  let added := addSweepBands P bands (sweepMidpoint column.x hi) column.starts removed.out
  ⟨added.out, removed.steps + added.steps + 12⟩

private theorem active_at_midpoint (band : SweepBand) {l r : ℝ} (h : l < r)
    (hL : band.left ≤ l ∨ r ≤ band.left) (hR : band.right ≤ l ∨ r ≤ band.right) :
    band.active (sweepMidpoint l r) ↔ band.left ≤ l ∧ r ≤ band.right := by
  obtain ⟨hx, hy⟩ := sweepMidpoint_in h
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨hL.resolve_right (fun h => hl.not_ge (hy.le.trans h)), hR.resolve_left (fun h => hr.not_ge (h.trans hx.le))⟩
  · rintro ⟨hl, hr⟩
    exact ⟨hl.trans_lt hx, hy.trans_le hr⟩

theorem advanceBandColumn_verified (P : Input n) (bands : Fin n → SweepBand) (lo hi : ℝ) (column : BandColumn n)
    (tree : Tree n) (hl : lo < column.x) (hr : column.x < hi)
    (hSep : ∀ i j, i ≠ j → Disjoint (bands i).openRegion (bands j).openRegion)
    (hGap : ∀ i, let band := bands i
      (band.left ≤ lo ∨ column.x ≤ band.left) ∧ (band.right ≤ lo ∨ column.x ≤ band.right) ∧
      (band.left ≤ column.x ∨ hi ≤ band.left) ∧ (band.right ≤ column.x ∨ hi ≤ band.right))
    (hStops : ∀ i, i ∈ column.ends ↔ (bands i).right = column.x)
    (hStarts : ∀ i, i ∈ column.starts ↔ (bands i).left = column.x)
    (hNoStops : column.ends.Nodup) (hNoStarts : column.starts.Nodup)
    (hTree : Balanced P tree) (hOrder : SweepOrder bands (sweepMidpoint lo column.x) tree)
    (hPresent : ∀ v, v ∈ tree.lines ↔ (bands v).active (sweepMidpoint lo column.x)) :
    let r := advanceBandColumn P bands lo hi column tree
    Balanced P r.out ∧ SweepOrder bands (sweepMidpoint column.x hi) r.out ∧
      (∀ v, v ∈ r.out.lines ↔ (bands v).active (sweepMidpoint column.x hi)) ∧
      r.steps ≤ (column.ends.length + column.starts.length) * (640 * n.log2 + 412) + 20 := by
  let before := sweepMidpoint lo column.x
  let after := sweepMidpoint column.x hi
  let removed := removeSweepBands P bands before column.ends tree
  let added := addSweepBands P bands after column.starts removed.out
  have hOld (v : Fin n) : (bands v).active before ↔ (bands v).left < column.x ∧ column.x ≤ (bands v).right := by
    obtain ⟨hlGap, hrGap, _, _⟩ := hGap v
    rw [active_at_midpoint _ hl hlGap hrGap]
    exact and_congr (⟨fun h => h.trans_lt hl, fun h => hlGap.resolve_right h.not_ge⟩) Iff.rfl
  have hAfter (v : Fin n) : (bands v).active after ↔ (bands v).left ≤ column.x ∧ column.x < (bands v).right := by
    obtain ⟨_, _, hlGap, hrGap⟩ := hGap v
    rw [active_at_midpoint _ hr hlGap hrGap]
    exact and_congr Iff.rfl ⟨fun h => hr.trans_le h, fun h => hrGap.resolve_left h.not_ge⟩
  have hEndActive (v : Fin n) (hv : v ∈ column.ends) : v ∈ tree.lines := by
    have he := (hStops v).mp hv
    exact (hPresent v).mpr ((hOld v).mpr ⟨(bands v).width.trans_eq he, he.symm.le⟩)
  obtain ⟨hRemoved, hOrderOld, hMemberRemoved, hCostRemove⟩ :=
    removeSweepBands_verified P bands before column.ends tree hTree hOrder hNoStops hEndActive
  have hRemain (v : Fin n) : v ∈ removed.out.lines ↔ (bands v).left < column.x ∧ column.x < (bands v).right := by
    rw [hMemberRemoved, hPresent, hOld, hStops]
    exact ⟨fun h => ⟨h.1.1, lt_of_le_of_ne h.1.2 (Ne.symm h.2)⟩,
      fun h => ⟨⟨h.1, h.2.le⟩, h.2.ne'⟩⟩
  have hActiveOld (v : Fin n) (hv : v ∈ removed.out.lines) : (bands v).active before :=
    (hPresent v).mp ((hMemberRemoved v).mp hv).1
  have hActiveAfter (v : Fin n) (hv : v ∈ removed.out.lines) : (bands v).active after := by
    have hh := (hRemain v).mp hv
    exact (hAfter v).mpr ⟨hh.1.le, hh.2⟩
  have hOrderNew := hOrderOld.move hSep hActiveOld hActiveAfter
  have hFresh (v : Fin n) (hv : v ∈ column.starts) : v ∉ removed.out.lines := by
    rw [hRemain, (hStarts v).mp hv]
    exact fun h => lt_irrefl _ h.1
  have hNew (v : Fin n) (hv : v ∈ column.starts) : (bands v).active after := by
    have he := (hStarts v).mp hv
    exact (hAfter v).mpr ⟨he.le, he.symm.trans_lt (bands v).width⟩
  obtain ⟨hAdded, hSorted, hMemberAdded, hCostAdd⟩ :=
    addSweepBands_verified P bands after column.starts removed.out hRemoved hOrderNew hSep hNoStarts hFresh hActiveAfter hNew
  refine ⟨hAdded, hSorted, ?_, ?_⟩
  · intro v
    change v ∈ added.out.lines ↔ (bands v).active after
    rw [hMemberAdded, hRemain, hStarts, hAfter]
    have hb := (bands v).width
    constructor
    · rintro (⟨hl, hr⟩ | he)
      · exact ⟨hl.le, hr⟩
      · exact ⟨he.le, he.symm.trans_lt hb⟩
    · rintro ⟨hl, hr⟩
      exact hl.lt_or_eq.elim (fun he => Or.inl ⟨he, hr⟩) Or.inr
  · change removed.steps + added.steps + 12 ≤ _
    change removed.steps ≤ _ at hCostRemove
    change added.steps ≤ _ at hCostAdd
    rw [Nat.add_mul]
    omega

end
end ConvexLean.AreaEnvelope
