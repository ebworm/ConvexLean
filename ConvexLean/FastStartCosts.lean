import ConvexLean.StartTargetValidity
import ConvexLean.FiniteMarkCount

/-! Measured window costs, including interval sorting and all threshold
    passes. The number of events is bounded by the generated chain turns. -/
noncomputable section
namespace ConvexLean.StartWindows

open Cost (Counted)
open IntervalEndpoints (fastWindowSelector)

variable {n : Nat}

def intervalSelector (P : Input n) : WindowSelector n :=
  fastWindowSelector P (RayRank.sortedMarks (CrossingBound.pairSlopes P))

private theorem log2_le_of_le_pow {x k : Nat} (h : x ≤ 2 ^ k) : x.log2 ≤ k := by
  by_cases hx : x = 0
  · simp [hx]
  · have hNext : x < 2 ^ (k + 1) := h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    exact Nat.le_of_lt_succ ((Nat.log2_lt hx).mpr hNext)

private theorem natural_pow_bound (n p : Nat) : n ^ p ≤ 2 ^ (wordBits n * p) := by
  rw [Nat.pow_mul]
  have hn := wordBits_bound n
  exact Nat.pow_le_pow_left (show n ≤ 2 ^ wordBits n by omega) p

theorem fastGroup_bounds {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hw : 0 < width) (ht : 4 ≤ t) (hwMax : width ≤ 16 * n) (htMax : t ≤ n)
    (group : List (Mark n)) (anchor : Mark n) (hGroup : ∀ m ∈ group, block width m = block width anchor)
    (hNe : group ≠ []) (hSize : group.length ≤ 256 * n ^ 3) (cap : Nat)
    (hCap : 5832 * CrossingBound.phi (2 * width : Nat) t ≤ (cap : ℝ)) :
    let pool := (roundPool P width t hw group).out
    let b := wordBits n
    let selected := intervalSelector P width t pool
    selected.steps + 12 * selected.out.length ≤ 44000 * width * t * b * group.length ∧
      selected.out.length ≤ 36 * cap * b := by
  let pool := (roundPool P width t hw group).out
  let b := wordBits n
  let r := group.length
  let M := pool.length
  let E := 2 * (IntervalEndpoints.poolIntervals P pool).out.length
  let A := width * t * b * r
  have hb : 1 ≤ b := wordBits_pos n
  have hr : 1 ≤ r := List.length_pos_iff.mpr hNe
  have hT : 1 ≤ t := by omega
  have hA : 1 ≤ A := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hw hT) hb) hr
  have hM : M ≤ 2 * width * r := roundPool_length P width t hw group
  obtain ⟨_, _, hCapRaw, hE, hPrice⟩ :=
    IntervalEndpoints.fastWindowSelector_window hx width t hw (by omega) group anchor hGroup hCap
  have hE' : E ≤ 2 * (t * M) := hE
  have hHugeM : M ≤ 8192 * n ^ 4 := calc
    _ ≤ 2 * width * r := hM
    _ ≤ 2 * (16 * n) * (256 * n ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hwMax) hSize
    _ = _ := by ring
  have hHugeE : E ≤ 16384 * n ^ 5 := calc
    _ ≤ 2 * (t * M) := hE'
    _ ≤ 2 * (n * (8192 * n ^ 4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul htMax hHugeM)
    _ = _ := by ring
  have hPowM : M ≤ 2 ^ (13 + b * 4) := by
    rw [Nat.pow_add]
    exact hHugeM.trans (Nat.mul_le_mul_left 8192 (natural_pow_bound n 4))
  have hPowE : E ≤ 2 ^ (14 + b * 5) := by
    rw [Nat.pow_add]
    exact hHugeE.trans (Nat.mul_le_mul_left 16384 (natural_pow_bound n 5))
  have hMlog : M.log2 + 1 ≤ 18 * b := by
    have h := log2_le_of_le_pow hPowM
    omega
  have hElog : E.log2 + 2 ≤ 21 * b := by
    have h := log2_le_of_le_pow hPowE
    omega
  have hSlog : (CrossingBound.pairSlopes P).card.log2 + 1 ≤ 3 * b := by
    have h := log2_le_of_le_pow ((CrossingBound.pairSlopes_card_le P).trans (natural_pow_bound n 2))
    change (CrossingBound.pairSlopes P).card.log2 ≤ b * 2 at h
    omega
  have hbA : b ≤ A := calc
    _ ≤ b * r := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left b hr
    _ ≤ (width * t) * (b * r) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (b * r) (Nat.mul_pos hw hT)
    _ = A := by dsimp [A]; ring
  have hME : t * M ≤ 2 * (width * t * r) := calc
    _ ≤ t * (2 * width * r) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring
  have hTM : t * M ≤ 2 * A := calc
    _ ≤ 2 * (width * t * r) := hME
    _ ≤ 2 * (width * t * (b * r)) := by
      have hR : r ≤ b * r := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right r hb
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (width * t) hR)
    _ = _ := by dsimp [A]; ring
  have hBE : b * E ≤ 4 * A := calc
    _ ≤ b * (2 * (t * M)) := Nat.mul_le_mul_left _ hE'
    _ ≤ b * (2 * (2 * (width * t * r))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hME)
    _ = _ := by dsimp [A]; ring
  have hSort : (120 * (E.log2 + 2)) * max 1 E ≤ 12600 * A := calc
    _ ≤ (120 * (21 * b)) * (E + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hElog) (max_le (by omega) (by omega))
    _ = 2520 * (b * E + b) := by ring
    _ ≤ _ := by have hh := Nat.mul_le_mul_left 2520 (Nat.add_le_add hBE hbA); omega
  have hEvents : (24 * ((CrossingBound.pairSlopes P).card.log2 + 1) + 108) * E ≤ 720 * A := calc
    _ ≤ (180 * b) * E := Nat.mul_le_mul_right E (by omega)
    _ = 180 * (b * E) := by ring
    _ ≤ _ := by have hh := Nat.mul_le_mul_left 180 hBE; omega
  have hPasses : (80 * E + 36) * (M.log2 + 1) ≤ 6408 * A := calc
    _ ≤ (80 * E + 36) * (18 * b) := Nat.mul_le_mul_left _ hMlog
    _ = 1440 * (b * E) + 648 * b := by ring
    _ ≤ _ := by have hh := Nat.add_le_add (Nat.mul_le_mul_left 1440 hBE) (Nat.mul_le_mul_left 648 hbA); omega
  have hState : (28 * t + 80) * M ≤ 216 * A := calc
    _ ≤ (108 * t) * M := Nat.mul_le_mul_right M (by omega)
    _ = 108 * (t * M) := by ring
    _ ≤ _ := by have hh := Nat.mul_le_mul_left 108 hTM; omega
  let selected := intervalSelector P width t pool
  have hPrice' : selected.steps ≤ (120 * (E.log2 + 2)) * max 1 E +
    (24 * ((CrossingBound.pairSlopes P).card.log2 + 1) + 108) * E + (80 * E + 36) * (M.log2 + 1) +
    (28 * t + 80) * M + 84 := hPrice
  have hCost : selected.steps ≤ 22000 * A := by omega
  have hCharge : 12 * selected.out.length ≤ selected.steps := IntervalEndpoints.fastWindowSelector_charge_output ..
  have hCount : selected.out.length ≤ 2 * cap * (M.log2 + 1) := hCapRaw
  change selected.steps + 12 * selected.out.length ≤ _ ∧ selected.out.length ≤ _
  constructor
  · exact (Nat.add_le_add hCost (hCharge.trans hCost)).trans_eq (by dsimp [A, r, b]; ring)
  · exact (hCount.trans (Nat.mul_le_mul_left (2 * cap) hMlog)).trans_eq (by ring)

private theorem roundMarkBudget_bound {n width t : Nat} (hw : 0 < width) (ht : 0 < t) (hMax : width ≤ 16 * n) :
    roundMarkBudget width t ≤ 52000 * width * t * wordBits n := by
  let b := wordBits n
  let w := 2 * width
  let A := width * t * b
  have hb : 1 ≤ b := wordBits_pos n
  have hA : 1 ≤ A := Nat.mul_pos (Nat.mul_pos hw ht) hb
  have hw' : w + 1 ≤ 3 * width := by dsimp [w]; omega
  have hX : w + 1 ≤ 64 * n := by dsimp [w]; omega
  have hp : w + 1 ≤ 2 ^ (6 + b) := by
    rw [Nat.pow_add]
    exact hX.trans (Nat.mul_le_mul_left 64 (by have hh := wordBits_bound n; change n ≤ 2 ^ wordBits n; omega))
  have hLog : (w + 1).log2 + 1 ≤ 8 * b := by have h := log2_le_of_le_pow hp; omega
  have hT : t ≤ A := calc
    _ ≤ (width * b) * t := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (Nat.mul_pos hw hb)
    _ = A := by dsimp [A]; ring
  have hLayers : (2100 * (w + 1) * ((w + 1).log2 + 1) + 12) * t ≤ 50412 * A := calc
    _ ≤ (2100 * (3 * width) * (8 * b) + 12) * t := Nat.mul_le_mul_right t
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw') hLog) _)
    _ = 50400 * A + 12 * t := by dsimp [A]; ring
    _ ≤ _ := by omega
  have hWT : width * t ≤ A := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (width * t) hb
  have hOutput : (40 * t + 128) * w ≤ 336 * A := calc
    _ ≤ (168 * t) * (2 * width) := Nat.mul_le_mul_right w (by omega)
    _ = 336 * (width * t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hWT
  have h : roundMarkBudget width t ≤ 52000 * A := by
    change (2100 * (w + 1) * ((w + 1).log2 + 1) + 12) * t + (40 * t + 128) * w + 72 ≤ 52000 * A
    omega
  exact h.trans_eq (by dsimp [A, b]; ring)

private theorem sorting_budget {m b factor : Nat} (hb : 0 < b) (hLog : m.log2 + 2 ≤ factor * b) :
    sortBudget m ≤ (120 * factor + 84) * (b * (m + 1)) := by
  have hMax : max 1 m ≤ m + 1 := max_le (by omega) (by omega)
  have hMB : m + 1 ≤ b * (m + 1) := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (m + 1) hb
  unfold sortBudget
  calc
    _ ≤ (120 * (factor * b)) * (m + 1) + 60 * m + 24 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hLog) hMax) _) _
    _ = (120 * factor) * (b * (m + 1)) + (60 * m + 24) := by ring
    _ ≤ (120 * factor) * (b * (m + 1)) + 84 * (b * (m + 1)) := Nat.add_le_add_left (by omega) _
    _ = _ := by ring

theorem fastPass_bounds {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hw : 0 < width) (ht : 4 ≤ t) (hwMax : width ≤ 16 * n) (htMax : t ≤ n)
    (current : List (Mark n)) (hSize : current.length ≤ 256 * n ^ 3) (cap : Nat)
    (hCap : 5832 * CrossingBound.phi (2 * width : Nat) t ≤ (cap : ℝ)) :
    let selected := startPass P (intervalSelector P) width t hw current
    selected.steps ≤ 110000 * width * t * wordBits n * (current.length + 1) ∧
      selected.out.length ≤ 36 * cap * wordBits n * (n / width + 1) := by
  let b := wordBits n
  let r := current.length
  let groups := blockGroups width current
  let run := runGroups P (intervalSelector P) width t hw groups.out
  let D := run.out.length
  let A := width * t * b * (r + 1)
  have hb : 0 < b := wordBits_pos n
  have hTr : 0 < t := by omega
  have hA : 1 ≤ A := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hw hTr) hb) (by omega)
  obtain ⟨hPerm, hGrouped⟩ := blockGroups_spec width current
  have hFlat : groups.out.flatten.length = r := hPerm.length_eq
  have hGroups := (groupCount_le groups.out hGrouped.nonempty).trans hFlat.le
  have hGroupLen (g : List (Mark n)) (hg : g ∈ groups.out) : g.length ≤ r :=
    (List.sublist_flatten_of_mem hg).length_le.trans hFlat.le
  have hEach (g : List (Mark n)) (hg : g ∈ groups.out) :
      let pool := (roundPool P width t hw g).out
      let selected := intervalSelector P width t pool
      selected.steps + 12 * selected.out.length ≤ 44000 * width * t * b * g.length ∧ selected.out.length ≤ 36 * cap * b := by
    have hNe : g ≠ [] := fun he => hGrouped.nonempty (he ▸ hg)
    cases g with
    | nil => exact (hNe rfl).elim
    | cons anchor rest =>
      have hBlock : ∀ mark ∈ anchor :: rest, block width mark = block width anchor :=
        fun mark hm => hGrouped.homogeneous _ hg mark hm anchor List.mem_cons_self
      exact fastGroup_bounds hx width t hw ht hwMax htMax (anchor :: rest) anchor hBlock hNe ((hGroupLen _ hg).trans hSize) cap hCap
  have hRun := runGroups_steps hx (intervalSelector P) width t hw groups.out (44000 * width * t * b) 0
    (fun g hg => by simpa using (hEach g hg).1)
  have hLength := startPass_length P (intervalSelector P) width t hw current (36 * cap * b)
    (fun g hg => (hEach g hg).2)
  have hRaw : D ≤ 2 * width * r := by
    have h := runGroups_length_by_mark P (intervalSelector P) width t hw groups.out (2 * width)
      (fun g _ => (IntervalEndpoints.fastWindowSelector_length_le hx width t hw g).trans (roundPool_length P width t hw g))
    rwa [hFlat] at h
  have hRlog : r.log2 + 2 ≤ 13 * b := by
    have hPow : r ≤ 2 ^ (8 + b * 3) := by
      rw [Nat.pow_add]
      exact hSize.trans (Nat.mul_le_mul_left 256 (natural_pow_bound n 3))
    have hh := log2_le_of_le_pow hPow
    omega
  have hHugeD : D ≤ 8192 * n ^ 4 := calc
    _ ≤ 2 * width * r := hRaw
    _ ≤ 2 * (16 * n) * (256 * n ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hwMax) hSize
    _ = _ := by ring
  have hDlog : D.log2 + 2 ≤ 19 * b := by
    have hPow : D ≤ 2 ^ (13 + b * 4) := by
      rw [Nat.pow_add]
      exact hHugeD.trans (Nat.mul_le_mul_left 8192 (natural_pow_bound n 4))
    have hh := log2_le_of_le_pow hPow
    omega
  have hBase : b * (r + 1) ≤ A := calc
    _ ≤ (width * t) * (b * (r + 1)) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (b * (r + 1)) (Nat.mul_pos hw hTr)
    _ = _ := by dsimp [A]; ring
  have hBase' : b * (D + 1) ≤ 3 * A := calc
    _ ≤ b * (2 * width * r + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hRaw)
    _ ≤ b * (3 * width * (r + 1)) := Nat.mul_le_mul_left _ (by
      rw [Nat.mul_succ]
      have hProd := Nat.mul_le_mul_right r (show 2 * width ≤ 3 * width by omega)
      omega)
    _ ≤ b * (3 * width * t * (r + 1)) := by
      apply Nat.mul_le_mul_left b
      apply Nat.mul_le_mul_right (r + 1)
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3 * width) hTr
    _ = _ := by dsimp [A]; ring
  have hSortR := (sorting_budget hb hRlog).trans (Nat.mul_le_mul_left (120 * 13 + 84) hBase)
  have hSortD := (sorting_budget hb hDlog).trans (Nat.mul_le_mul_left (120 * 19 + 84) hBase')
  have hSort := blockGroups_steps width current
  have hUnique := uniqueMarks_steps run.out
  have hDP := roundMarkBudget_bound hw hTr hwMax
  have hRun' : run.steps ≤ (roundMarkBudget width t + 44000 * width * t * b) * r + 20 * groups.out.length + 4 := by
    rw [hFlat] at hRun
    exact hRun
  have hBudget : (roundMarkBudget width t + 44000 * width * t * b) * r ≤ 96000 * A := calc
    _ ≤ (52000 * width * t * b + 44000 * width * t * b) * (r + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right hDP _) (by omega)
    _ = _ := by dsimp [A]; ring
  have hR' : r + 1 ≤ b * (r + 1) := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (r + 1) hb
  have hR : r ≤ A := (Nat.le_succ r).trans (hR'.trans hBase)
  change groups.steps ≤ 120 * (r.log2 + 2) * max 1 r + 48 * r + 12 at hSort
  have hSortedCost : groups.steps ≤ sortBudget r := hSort.trans (by unfold sortBudget; omega)
  have hGroupCost : groups.steps ≤ 1644 * A := hSortedCost.trans hSortR
  have hUnique' : (uniqueMarks run.out).steps ≤ sortBudget D := hUnique
  have hDedupCost : (uniqueMarks run.out).steps ≤ 7092 * A := hUnique'.trans (hSortD.trans_eq (by ring))
  refine ⟨?_, hLength⟩
  have hCost : groups.steps + run.steps + (uniqueMarks run.out).steps + 8 ≤ 110000 * A := by omega
  exact hCost.trans_eq (by dsimp [A, r, b]; ring)

private theorem stage_width {d U last k : Nat} (hk : k ≤ last) (hLoad : d * U ≤ 2 * n)
    (hU : U ≤ n) (hLast : scale last ≤ U / 8) :
    scaleWidth d k ≤ 16 * n ∧ scale k ≤ n ∧ 4 * (d * scale k) ≤ n := by
  have hT := (scale_mono hk).trans hLast
  have ht : scale k * 8 ≤ U := (Nat.le_div_iff_mul_le (by decide)).mp hT
  have hd := (Nat.mul_le_mul_left d ht).trans hLoad
  have hNorm : d * (scale k * 8) = 8 * (d * scale k) := by ring
  have hWidth : scaleWidth d k = 64 * (d * scale k) := by unfold scaleWidth; ring
  rw [hNorm] at hd
  exact ⟨by rw [hWidth]; omega, (hT.trans (Nat.div_le_self _ _)).trans hU, by omega⟩

private theorem stage_count_polynomial {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (d : Nat) (hd : 0 < d) (hdn : d ≤ n) (k : Nat) :
    let initial := (initialMarks P (RayRank.sortedMarks (CrossingBound.pairSlopes P)) (scaleWidth d 0)).out
    (stageInput P (intervalSelector P) d hd initial k).length ≤ 256 * n ^ 3 := by
  let sorted := RayRank.sortedMarks (CrossingBound.pairSlopes P)
  let initial := (initialMarks P sorted (scaleWidth d 0)).out
  cases k with
  | zero =>
    change initial.length ≤ 256 * n ^ 3
    calc
      _ ≤ scaleWidth d 0 * n := (initialMarks_bounds P sorted (scaleWidth d 0)).1
      _ = 256 * d * n := by simp only [scaleWidth, scale, Nat.pow_zero, Nat.mul_one]; ring
      _ ≤ 256 * n * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdn)
      _ ≤ _ := by
        have hn : 1 ≤ n := hd.trans_le hdn
        have hm : 256 * n * n * 1 ≤ 256 * n * n * n := Nat.mul_le_mul_left _ hn
        calc
          _ = 256 * n * n * 1 := by ring
          _ ≤ _ := hm
          _ = _ := by ring
  | succ j =>
    let selected := (selectStarts P (intervalSelector P) sorted d j hd).out
    change selected.length ≤ _
    have hN : selected.Nodup := selectStarts_nodup ..
    have hG (m : Mark n) (hm : m ∈ selected) : m ∈ globalMarks P :=
      selectStarts_global (fastWindowSelector_selectsGlobal P hx) sorted d j hd hm
    exact (mark_list_length_le P selected hN hG).trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (n ^ 3) (by decide : 1 ≤ 256))

private theorem fastInitial_steps (P : Input n) (d : Nat) (hd : 0 < d) (hn : 0 < n) :
    (initialMarks P (RayRank.sortedMarks (CrossingBound.pairSlopes P)) (scaleWidth d 0)).steps + 12 ≤
      40000 * d * n * wordBits n := by
  let b := wordBits n
  let S := CrossingBound.pairSlopes P
  have hb : 0 < b := wordBits_pos n
  have hLog : S.card.log2 + 1 ≤ 3 * b := by
    have hh := log2_le_of_le_pow ((CrossingBound.pairSlopes_card_le P).trans (natural_pow_bound n 2))
    change S.card.log2 ≤ b * 2 at hh
    omega
  have hInit := (initialMarks_bounds P (RayRank.sortedMarks S) (scaleWidth d 0)).2
  rw [RayRank.sortedMarks_size] at hInit
  have hWidth : scaleWidth d 0 = 256 * d := by simp only [scaleWidth, scale, Nat.pow_zero, Nat.mul_one]; ring
  rw [hWidth] at hInit
  have hInput : d * n * b ≥ 1 := Nat.mul_pos (Nat.mul_pos hd hn) hb
  have hnD : n ≤ d * n * b := calc
    _ ≤ (d * b) * n := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (Nat.mul_pos hd hb)
    _ = _ := by ring
  have hRate : ((24 * (S.card.log2 + 1) + 56) * (256 * d) + 28) * n ≤ 32768 * (d * n * b) + 28 * n := calc
    _ ≤ ((128 * b) * (256 * d) + 28) * n := Nat.mul_le_mul_right n
      (Nat.add_le_add_right (Nat.mul_le_mul_right (256 * d) (by omega)) 28)
    _ = _ := by ring
  change (initialMarks P (RayRank.sortedMarks S) (scaleWidth d 0)).steps + 12 ≤ _
  rw [hWidth]
  have hBound := hInit.trans (Nat.add_le_add_right hRate 16)
  have h : (initialMarks P (RayRank.sortedMarks S) (256 * d)).steps + 12 ≤ 40000 * (d * n * b) := by omega
  exact h.trans_eq (by dsimp [b]; ring)

theorem fastSelectStarts_bounds {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    {d U last : Nat} (hd : 0 < d) (hdn : d ≤ n) (hLoad : d * U ≤ 2 * n) (hU : U ≤ n)
    (hLast : scale last ≤ U / 8) (cap : Nat → Nat)
    (hCap : ∀ j ≤ last, 5832 * CrossingBound.phi (2 * scaleWidth d j : Nat) (scale j) ≤ (cap j : ℝ)) :
    let sorted := RayRank.sortedMarks (CrossingBound.pairSlopes P)
    let selected := selectStarts P (intervalSelector P) sorted d last hd
    let b := wordBits n
    let capFor := fun k => 36 * cap k * b * (n / scaleWidth d k + 1)
    let inputCap := fun k => match k with | 0 => 256 * d * n | j + 1 => capFor j
    selected.out.length ≤ capFor last ∧
    selected.steps ≤ 40000 * d * n * b +
      ((List.range (last + 1)).map (fun j => 110000 * scaleWidth d j * scale j * b * (inputCap j + 1))).sum + 12 * last := by
  let sorted := RayRank.sortedMarks (CrossingBound.pairSlopes P)
  let selected := selectStarts P (intervalSelector P) sorted d last hd
  let b := wordBits n
  let capFor := fun k => 36 * cap k * b * (n / scaleWidth d k + 1)
  let inputCap := fun k => match k with | 0 => 256 * d * n | j + 1 => capFor j
  let initial := initialMarks P sorted (scaleWidth d 0)
  let current := stageInput P (intervalSelector P) d hd initial.out
  have hEach (j : Nat) (hj : j ≤ last) :
      let next := startPass P (intervalSelector P) (scaleWidth d j) (scale j) (scaleWidth_pos hd j) (current j)
      next.steps ≤ 110000 * scaleWidth d j * scale j * b * ((current j).length + 1) ∧ next.out.length ≤ capFor j := by
    obtain ⟨hw, ht, _⟩ := stage_width hj hLoad hU hLast
    exact fastPass_bounds hx (scaleWidth d j) (scale j) (scaleWidth_pos hd j) (scale_ge_four j) hw ht (current j)
      (stage_count_polynomial hx d hd hdn j) (cap j) (hCap j hj)
  have hCurr (j : Nat) (hj : j ≤ last) : (current j).length ≤ inputCap j := by
    cases j with
    | zero =>
      have hInit := (initialMarks_bounds P sorted (scaleWidth d 0)).1
      change (initialMarks P sorted (scaleWidth d 0)).out.length ≤ 256 * d * n
      have hWidth : scaleWidth d 0 = 256 * d := by simp only [scaleWidth, scale, Nat.pow_zero, Nat.mul_one]; ring
      simpa only [hWidth] using hInit
    | succ j =>
      change (stageInput P (intervalSelector P) d hd initial.out (j + 1)).length ≤ capFor j
      rw [stageInput_out]
      exact (hEach j (by omega)).2
  refine ⟨?_, ?_⟩
  · change (stageInput P (intervalSelector P) d hd initial.out (last + 1)).length ≤ capFor last
    rw [stageInput_out]
    exact (hEach last le_rfl).2
  · have hSum := sum_map_le (List.range (last + 1)) (fun j hj =>
      ((hEach j (by simpa using hj)).1).trans
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hCurr j (by simpa using hj)))))
    have hInit := fastInitial_steps P d hd (hd.trans_le hdn)
    change initial.steps + (iteratePasses P (intervalSelector P) d hd initial.out last).steps + 12 ≤ _
    rw [iteratePasses_steps]
    change initial.steps + 12 ≤ _ at hInit
    change ((List.range (last + 1)).map (fun j =>
      (startPass P (intervalSelector P) (scaleWidth d j) (scale j) (scaleWidth_pos hd j) (current j)).steps)).sum ≤ _ at hSum
    convert Nat.add_le_add_right (Nat.add_le_add hInit hSum) (12 * last) using 1
    ring

private def geometricCap (d t : Nat) : Nat := Nat.ceil (5832 * CrossingBound.phi (128 * d * t : Nat) t)

private theorem geometricCap_enough (d k : Nat) :
    5832 * CrossingBound.phi (2 * scaleWidth d k : Nat) (scale k) ≤ (geometricCap d (scale k) : ℝ) := by
  have hw : 2 * scaleWidth d k = 128 * d * scale k := by unfold scaleWidth; ring
  rw [hw]
  exact Nat.le_ceil _

private theorem geometricCap_rate {d t : Nat} (hd : 0 < d) (ht : 0 < t) :
    (geometricCap d t : ℝ) ≤ 100000000 * ((d : ℝ) * Real.sqrt d + (d : ℝ) ^ 2 / t) := by
  let D : ℝ := d
  let T : ℝ := t
  let s := Real.sqrt D
  have hD : 1 ≤ D := by dsimp [D]; exact_mod_cast (show 1 ≤ d from hd)
  have hT : 0 < T := by dsimp [T]; exact_mod_cast ht
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = D := Real.sq_sqrt (by linarith)
  have hsOne : 1 ≤ s := (sq_le_sq₀ (by norm_num) hs).mp (by rw [hsSq]; simpa using hD)
  have hsD : 1 ≤ D * s := by nlinarith only [mul_le_mul hD hsOne (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ D)]
  have hTerm : (0 : ℝ) ≤ D ^ 2 / T := by positivity
  have hRatio : (128 * D * T) / T = 128 * D := by field_simp
  have hPower : (128 * D * T) ^ 2 / T ^ 3 = 16384 * (D ^ 2 / T) := by field_simp; ring
  have hRoot : Real.sqrt ((128 * D) ^ 3) ≤ 2048 * D * s := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    calc
      _ = 2097152 * D ^ 3 := by ring
      _ ≤ 4194304 * D ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by rw [mul_pow, hsSq]; ring
  have hNonneg : 0 ≤ 5832 * CrossingBound.phi (128 * d * t : Nat) t := by
    unfold CrossingBound.phi
    positivity
  have hRound := Nat.ceil_lt_add_one hNonneg
  unfold geometricCap
  refine hRound.le.trans ?_
  have he : CrossingBound.phi (128 * d * t : Nat) t = Real.sqrt ((128 * D) ^ 3) + 16384 * (D ^ 2 / T) := by
    unfold CrossingBound.phi
    push_cast
    change Real.sqrt ((128 * D * T / T) ^ 3) + (128 * D * T) ^ 2 / T ^ 3 = _
    rw [hRatio, hPower]
  rw [he]
  change 5832 * (Real.sqrt ((128 * D) ^ 3) + 16384 * (D ^ 2 / T)) + 1 ≤ 100000000 * (D * s + D ^ 2 / T)
  linarith only [hRoot, hsD, hTerm]

private theorem geometric_count_rate {n d t : Nat} (hd : 0 < d) (ht : 0 < t) (hLoad : 4 * (d * t) ≤ n) :
    ((36 * geometricCap d t * wordBits n * (n / (64 * d * t) + 1) : Nat) : ℝ) ≤
      10000000000 * PaperRates.marksBudget n (wordBits n) d (Real.sqrt d) t := by
  let w := 64 * d * t
  let N : ℝ := n
  let D : ℝ := d
  let T : ℝ := t
  let B : ℝ := wordBits n
  let s := Real.sqrt D
  have hD : 0 < D := by dsimp [D]; exact_mod_cast hd
  have hT : 0 < T := by dsimp [T]; exact_mod_cast ht
  have hN : 0 ≤ N := by positivity
  have hB : 0 ≤ B := by positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hW : 0 < (w : ℝ) := by dsimp [w]; positivity
  have hW' : D * T ≤ (w : ℝ) := by dsimp [D, T, w]; push_cast; nlinarith [mul_nonneg hD.le hT.le]
  have hDiv : ((n / w : Nat) : ℝ) ≤ N / (D * T) :=
    ((le_div_iff₀ hW).mpr (by dsimp [N]; exact_mod_cast Nat.div_mul_le_self n w)).trans
      (div_le_div_of_nonneg_left hN (mul_pos hD hT) hW')
  have hOne : 1 ≤ N / (D * T) := by
    apply (le_div_iff₀ (mul_pos hD hT)).mpr
    have hCast : 4 * (D * T) ≤ N := by dsimp [D, T, N]; exact_mod_cast hLoad
    nlinarith [mul_nonneg hD.le hT.le]
  have hWindows : ((n / w : Nat) : ℝ) + 1 ≤ 2 * (N / (D * T)) := by linarith
  have hSmall := geometricCap_rate hd ht
  push_cast
  change 36 * (geometricCap d t : ℝ) * B * (((n / w : Nat) : ℝ) + 1) ≤ _
  calc
    _ ≤ 36 * (100000000 * (D * s + D ^ 2 / T)) * B * (2 * (N / (D * T))) := by gcongr
    _ = 7200000000 * PaperRates.marksBudget N B D s T := by
      unfold PaperRates.marksBudget
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold PaperRates.marksBudget; positivity)

private theorem marksBudget_double {N B D s t : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) (hs : 0 ≤ s) (ht : 0 < t) :
    PaperRates.marksBudget N B D s t ≤ 4 * PaperRates.marksBudget N B D s (2 * t) := by
  have hEq : 4 * PaperRates.marksBudget N B D s (2 * t) = (2 * (N * s / t) + N * D / t ^ 2) * B := by
    unfold PaperRates.marksBudget
    field_simp
    ring
  rw [hEq]
  unfold PaperRates.marksBudget
  apply mul_le_mul_of_nonneg_right _ hB
  have hTerm : 0 ≤ N * s / t := by positivity
  linarith only [hTerm]

private theorem marksBudget_one {N B D s t : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D) (hs : 1 ≤ s)
    (ht : 0 < t) (hn : t ≤ N) : 1 ≤ PaperRates.marksBudget N B D s t := by
  have hN : 0 ≤ N := ht.le.trans hn
  have hFirst : 1 ≤ N * s / t := by
    apply (le_div_iff₀ ht).mpr
    have hNs : N ≤ N * s := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hN
    simpa only [one_mul] using hn.trans hNs
  have hNext : 0 ≤ N * D / t ^ 2 := by positivity
  have hSum : 1 ≤ N * s / t + N * D / t ^ 2 := by linarith
  unfold PaperRates.marksBudget
  simpa only [one_mul] using mul_le_mul hSum hB (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ N * s / t + N * D / t ^ 2)

private theorem real_mul_ge_one {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x * y := by
  simpa only [one_mul] using mul_le_mul hx hy (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ x)

private theorem scale_sum_length (k : Nat) : ((List.range (k + 1)).map scale).sum ≤ 2 * scale k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, scale_succ]
    omega

private theorem sum_bound_cast {f : Nat → Nat} {g : Nat → ℝ} (xs : List Nat) (h : ∀ i ∈ xs, (f i : ℝ) ≤ g i) :
    ((xs.map f).sum : ℝ) ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    exact add_le_add (h a List.mem_cons_self) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem sum_affine_scale (xs : List Nat) (A B : ℝ) :
    (xs.map (fun i => A * (scale i : ℝ) + B)).sum = A * ((xs.map scale).sum : ℝ) + B * xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring

private theorem levels_le_wordBits {last : Nat} (hLast : scale last ≤ n) : last + 1 ≤ wordBits n := by
  have hScale : scale last = 2 ^ (last + 2) := by unfold scale; rw [Nat.pow_add]; ring
  have hPow : 2 ^ (last + 2) ≤ 2 ^ wordBits n := by
    rw [← hScale]
    have h := wordBits_bound n
    omega
  by_contra! hh
  exact hPow.not_gt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem fastSelectStarts_rates {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    {d U last : Nat} (hd : 0 < d) (hdn : d ≤ n) (hLoad : d * U ≤ 2 * n)
    (hU : U ≤ n) (hLast : scale last ≤ U / 8) :
    let selected := selectStarts P (intervalSelector P) (RayRank.sortedMarks (CrossingBound.pairSlopes P)) d last hd
    (selected.out.length : ℝ) ≤ 10000000000 * PaperRates.marksBudget n (wordBits n) d (Real.sqrt d) (scale last) ∧
    (selected.steps : ℝ) ≤ 100000000000000000000 * PaperRates.selectBudget n (wordBits n) d (Real.sqrt d) (scale last) := by
  let N : ℝ := n
  let D : ℝ := d
  let B : ℝ := wordBits n
  let s := Real.sqrt D
  let cap := fun j => geometricCap d (scale j)
  let capFor := fun k => 36 * cap k * wordBits n * (n / scaleWidth d k + 1)
  let inputCap := fun k => match k with | 0 => 256 * d * n | j + 1 => capFor j
  let A := N * D * s * B ^ 2
  let C := N * D ^ 2 * B ^ 2
  let charge := fun j => 110000 * scaleWidth d j * scale j * wordBits n * (inputCap j + 1)
  let levels := List.range (last + 1)
  have hD : 1 ≤ D := by dsimp [D]; exact_mod_cast (show 1 ≤ d from hd)
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n from hd.trans_le hdn)
  have hB : 1 ≤ B := by dsimp [B]; exact_mod_cast (show 1 ≤ wordBits n from wordBits_pos n)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsOne : 1 ≤ s := (sq_le_sq₀ (by norm_num) hs).mp (by rw [Real.sq_sqrt (by linarith)]; simpa using hD)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨hLen, hTime⟩ := fastSelectStarts_bounds hx hd hdn hLoad hU hLast cap (fun j _ => geometricCap_enough d j)
  have hCapRate (j : Nat) (hj : j ≤ last) : (capFor j : ℝ) ≤ 10000000000 * PaperRates.marksBudget N B D s (scale j) :=
    geometric_count_rate hd (by have h := scale_ge_four j; omega) (stage_width hj hLoad hU hLast).2.2
  refine ⟨(by exact_mod_cast hLen : _ ≤ (capFor last : ℝ)).trans (hCapRate last le_rfl), ?_⟩
  have hEach (j : Nat) (hj : j ≤ last) : (charge j : ℝ) ≤ 1000000000000000000 * (A * (scale j : ℝ) + C) := by
    cases j with
    | zero =>
      have hOne : 1 ≤ D * N := by nlinarith only [mul_le_mul hD hN (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ D)]
      have hBase : D * N ≤ D * N * B := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ D * N)
      change ((110000 * scaleWidth d 0 * scale 0 * wordBits n * (256 * d * n + 1) : Nat) : ℝ) ≤ _
      push_cast
      have hW : ((scaleWidth d 0 : Nat) : ℝ) = 256 * D := by simp [scaleWidth, scale, D]; ring
      rw [hW]
      change 110000 * (256 * D) * 4 * B * (256 * D * N + 1) ≤ 1000000000000000000 * (A * 4 + C)
      have hBase' : 256 * D * N + 1 ≤ 257 * (D * N) := by linarith
      have hDNB : 28948480000 * (N * D ^ 2 * B) ≤ 28948480000 * C := by
        dsimp [C]
        have hb2 : B ≤ B ^ 2 := by nlinarith
        gcongr
      calc
        _ ≤ 110000 * (256 * D) * 4 * B * (257 * (D * N)) := by gcongr
        _ = 28948480000 * (N * D ^ 2 * B) := by ring
        _ ≤ 28948480000 * C := hDNB
        _ ≤ _ := by linarith only [hA, hC]
    | succ j =>
      let T : ℝ := scale (j + 1)
      have hT : 0 < T := by dsimp [T]; exact_mod_cast (by have h := scale_ge_four (j + 1); omega : 0 < scale (j + 1))
      have htN : T ≤ N := by dsimp [T, N]; exact_mod_cast (stage_width (show j + 1 ≤ last from hj) hLoad hU hLast).2.1
      have hPrev := hCapRate j (by omega)
      have hPrevPos : (0 : ℝ) < (scale j : ℝ) := by exact_mod_cast (by have h := scale_ge_four j; omega : 0 < scale j)
      have hDouble := marksBudget_double (by positivity : 0 ≤ N) (by positivity : 0 ≤ B) hs hPrevPos (D := D)
      have hScale : T = 2 * (scale j : ℝ) := by dsimp [T]; rw [scale_succ]; push_cast; rfl
      rw [← hScale] at hDouble
      have hBase := marksBudget_one hB (by positivity : 0 ≤ D) hsOne hT htN
      have hBefore : (capFor j : ℝ) + 1 ≤ 50000000000 * PaperRates.marksBudget N B D s T := by linarith
      have hW : ((scaleWidth d (j + 1) : Nat) : ℝ) = 64 * D * T := by simp [scaleWidth, D, T]
      change ((110000 * scaleWidth d (j + 1) * scale (j + 1) * wordBits n * (capFor j + 1) : Nat) : ℝ) ≤ _
      push_cast
      rw [hW]
      change 110000 * (64 * D * T) * T * B * ((capFor j : ℝ) + 1) ≤ 1000000000000000000 * (A * T + C)
      calc
        _ ≤ 110000 * (64 * D * T) * T * B * (50000000000 * PaperRates.marksBudget N B D s T) := by gcongr
        _ = 352000000000000000 * (A * T + C) := by unfold PaperRates.marksBudget; dsimp [A, C]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hSum := sum_bound_cast levels (fun j hj => hEach j (by simpa [levels] using hj))
  rw [show (fun j => (1000000000000000000 : ℝ) * (A * (scale j : ℝ) + C)) =
    (fun j => (1000000000000000000 * A) * (scale j : ℝ) + 1000000000000000000 * C) by funext j; ring,
    sum_affine_scale] at hSum
  have hDyadic : (((levels.map scale).sum : Nat) : ℝ) ≤ 2 * (scale last : ℝ) := by exact_mod_cast scale_sum_length last
  have hCount : (levels.length : ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast (by simpa [levels] using levels_le_wordBits (stage_width le_rfl hLoad hU hLast).2.1 : levels.length ≤ wordBits n)
  have hCount' : (last : ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast (Nat.le_succ last).trans (levels_le_wordBits (stage_width le_rfl hLoad hU hLast).2.1)
  have hTime' : ((selectStarts P (intervalSelector P) (RayRank.sortedMarks (CrossingBound.pairSlopes P)) d last hd).steps : ℝ) ≤
     40000 * D * N * B + ((levels.map charge).sum : ℝ) + 12 * (last : ℝ) := by
    let spent := (selectStarts P (intervalSelector P) (RayRank.sortedMarks (CrossingBound.pairSlopes P)) d last hd).steps
    have hNat : spent ≤ 40000 * d * n * wordBits n + (levels.map charge).sum + 12 * last := hTime
    have hReal : (spent : ℝ) ≤ ((40000 * d * n * wordBits n + (levels.map charge).sum + 12 * last : Nat) : ℝ) := by
      exact_mod_cast hNat
    push_cast at hReal
    push_cast
    exact hReal
  have hInit : 40000 * D * N * B ≤ 40000 * (C * B) := by
    dsimp [C]
    have hDB : D ≤ D ^ 2 := by nlinarith
    have hBB : B ≤ B ^ 3 := by nlinarith [sq_nonneg (B - 1), mul_nonneg (by linarith : 0 ≤ B - 1) (sq_nonneg B)]
    calc
      _ = 40000 * N * D * B := by ring
      _ ≤ 40000 * N * D ^ 2 * B ^ 3 := by gcongr
      _ = _ := by ring
  have hOver : 12 * (last : ℝ) ≤ 12 * (C * B) := by
    apply (mul_le_mul_of_nonneg_left hCount' (by norm_num : (0 : ℝ) ≤ 12)).trans
    have hC1 : 1 ≤ C := real_mul_ge_one (real_mul_ge_one hN (by simpa using pow_le_pow_left₀ (by norm_num) hD 2))
      (by simpa using pow_le_pow_left₀ (by norm_num) hB 2)
    simpa only [one_mul] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC1 (by positivity : 0 ≤ B)) (by norm_num : (0 : ℝ) ≤ 12)
  change _ ≤ 100000000000000000000 * PaperRates.selectBudget N B D s (scale last)
  have hDy := mul_le_mul_of_nonneg_left hDyadic (show 0 ≤ 1000000000000000000 * A by positivity)
  have hCo := mul_le_mul_of_nonneg_left hCount (show 0 ≤ 1000000000000000000 * C by positivity)
  have hNonneg1 : 0 ≤ A * (scale last : ℝ) := by positivity
  have hNonneg2 : 0 ≤ C * B := by positivity
  have hEq : PaperRates.selectBudget N B D s (scale last) = A * (scale last : ℝ) + C * B := by
    unfold PaperRates.selectBudget
    dsimp [A, C]
    ring
  rw [hEq]
  linarith only [hTime', hSum, hInit, hOver, hDy, hCo, hNonneg1, hNonneg2]

private theorem marksBudget_le_selectBudget {N B D s T : ℝ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    (hD : 1 ≤ D) (hs : 0 ≤ s) (hT : 1 ≤ T) :
    PaperRates.marksBudget N B D s T ≤ PaperRates.selectBudget N B D s T := by
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hB3 : B ≤ B ^ 3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ B - 1) (sq_nonneg B)]
  have hD2 : D ≤ D ^ 2 := by nlinarith
  unfold PaperRates.marksBudget PaperRates.selectBudget
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ N * s * B := mul_le_mul_of_nonneg_right (div_le_self (by positivity) hT) (by positivity)
      _ ≤ N * D * s * T * B ^ 2 := by
        have hND : N ≤ N * D := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ N)
        have hNDS : N * s ≤ N * D * s := mul_le_mul_of_nonneg_right hND hs
        have hStage : N * D * s ≤ N * D * s * T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ N * D * s)
        exact mul_le_mul (hNDS.trans hStage) hB2 (by linarith) (by positivity)
  · calc
      _ ≤ N * D * B := mul_le_mul_of_nonneg_right (div_le_self (by positivity) hT2) (by positivity)
      _ ≤ _ := by gcongr

theorem fastSelectBothRuns_rates (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    {d U last : Nat} (hd : 0 < d) (hdn : d ≤ n) (hLoad : d * U ≤ 2 * n)
    (hU : U ≤ n) (hLast : scale last ≤ U / 8) :
    let sorted := fun tag => RayRank.sortedMarks (CrossingBound.pairSlopes (inRun P tag))
    let result := selectBothRuns P (fun tag => intervalSelector (inRun P tag)) sorted d last hd
    (result.out.length : ℝ) ≤ 20000000000 * PaperRates.marksBudget n (wordBits n) d (Real.sqrt d) (scale last) ∧
    (result.steps : ℝ) ≤ 300000000000000000000 * PaperRates.selectBudget n (wordBits n) d (Real.sqrt d) (scale last) := by
  let sorted := fun tag => RayRank.sortedMarks (CrossingBound.pairSlopes (inRun P tag))
  let choose := fun tag => intervalSelector (inRun P tag)
  let result := selectBothRuns P choose sorted d last hd
  let A := PaperRates.marksBudget n (wordBits n) d (Real.sqrt d) (scale last)
  let B := PaperRates.selectBudget n (wordBits n) d (Real.sqrt d) (scale last)
  have hX (tag : Bool) : Function.Injective fun i => ((inRun P tag).pt i).1 := by simpa only [inRun_x] using hx
  obtain ⟨hUpLen, hUpTime⟩ := fastSelectStarts_rates (hX false) hd hdn hLoad hU hLast
  obtain ⟨hDownLen, hDownTime⟩ := fastSelectStarts_rates (hX true) hd hdn hLoad hU hLast
  have hLength : (result.out.length : ℝ) ≤ 20000000000 * A := by
    change ((selectBothRuns P choose sorted d last hd).out.length : ℝ) ≤ _
    rw [selectBothRuns_length]
    push_cast
    dsimp only [A, sorted, choose]
    linarith only [hUpLen, hDownLen]
  have hRatio : A ≤ B := marksBudget_le_selectBudget (by exact_mod_cast hd.trans_le hdn)
    (by exact_mod_cast wordBits_pos n) (by exact_mod_cast hd) (Real.sqrt_nonneg _)
    (by exact_mod_cast (show 1 ≤ scale last from (by decide : 1 ≤ 4).trans (scale_ge_four last)))
  have hNonneg : 1 ≤ B := by
    unfold B PaperRates.selectBudget
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hd.trans_le hdn
    have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hB : (1 : ℝ) ≤ wordBits n := by exact_mod_cast wordBits_pos n
    have hTerm : (1 : ℝ) ≤ (n : ℝ) * (d : ℝ) ^ 2 * (wordBits n : ℝ) ^ 3 :=
      real_mul_ge_one (real_mul_ge_one hN (by simpa using pow_le_pow_left₀ (by norm_num) hD 2))
        (by simpa using pow_le_pow_left₀ (by norm_num) hB 3)
    have hFirst : 0 ≤ (n : ℝ) * d * Real.sqrt d * scale last * (wordBits n : ℝ) ^ 2 := by positivity
    linarith only [hTerm, hFirst]
  refine ⟨hLength, ?_⟩
  change ((selectBothRuns P choose sorted d last hd).steps : ℝ) ≤ 300000000000000000000 * B
  rw [selectBothRuns_steps]
  push_cast
  dsimp only [A, B, sorted, choose] at hRatio hNonneg ⊢
  linarith only [hUpTime, hDownTime, hUpLen, hDownLen, hRatio, hNonneg]

theorem fastStartDriver_direct (P : Input n) (method : TestMethod)
    (hDirect : directCase method n (wordBits n) (Estimate.estimate P).out) :
    let sorted := fun tag => RayRank.sortedMarks (CrossingBound.pairSlopes (inRun P tag))
    let result := startDriver P method (fun tag => intervalSelector (inRun P tag)) sorted
    result.out.2 = StartTargets.initial (List.finRange n) ∧
      result.steps ≤ 1300 * ((n + 1) ^ 2 * wordBits n) := by
  let b := wordBits n
  let work := (n + 1) ^ 2 * b
  have hb : 0 < b := wordBits_pos n
  have hWork : n + 1 ≤ work := by
    have hSquare : n + 1 ≤ (n + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact hSquare.trans (Nat.le_mul_of_pos_right _ hb)
  have hEstimate := Estimate.estimate_steps_square_log P b hb (wordBits_bound n)
  simp only [startDriver, chooseTargets, ite_eq_left hDirect]
  refine ⟨trivial, ?_⟩
  change (Estimate.estimate P).steps + (16 * n + 48) + 12 ≤ 1300 * work
  omega

theorem fastStartDriver_indirect (P : Input n) (method : TestMethod)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : 0 < (Estimate.estimate P).out)
    (hUn : (Estimate.estimate P).out ≤ n)
    (hIndirect : ¬ directCase method n (wordBits n) (Estimate.estimate P).out) :
    let U := (Estimate.estimate P).out
    let d := PaperRates.loadParameter n U
    let b := wordBits n
    let sorted := fun tag => RayRank.sortedMarks (CrossingBound.pairSlopes (inRun P tag))
    let result := startDriver P method (fun tag => intervalSelector (inRun P tag)) sorted
    ∃ last marks, result.out.2 = .finite marks ∧ allowedLength method d U (scale last) ∧
      scale last ≤ U / 8 ∧ ¬ allowedLength method d U (scale (last + 1)) ∧
      (marks.length : ℝ) ≤ 20000000000 * PaperRates.marksBudget n b d (Real.sqrt d) (scale last) ∧
      (result.steps : ℝ) ≤ 1400 * ((n + 1) ^ 2 * b) +
        300000000000000000000 * PaperRates.selectBudget n b d (Real.sqrt d) (scale last) := by
  let U := (Estimate.estimate P).out
  let d := PaperRates.loadParameter n U
  let b := wordBits n
  let work := (n + 1) ^ 2 * b
  let sorted := fun tag => RayRank.sortedMarks (CrossingBound.pairSlopes (inRun P tag))
  let choose := fun tag => intervalSelector (inRun P tag)
  have hb : 0 < b := wordBits_pos n
  have hn : 0 < n := hU.trans_le hUn
  have hdn : d ≤ n := loadParameter_le hU hn
  obtain ⟨hLo, hHi⟩ := PaperRates.loadParameter_bounds hU hUn
  have hd : 0 < d := by
    by_contra! hh
    change n ≤ d * U at hLo
    simp [Nat.eq_zero_of_le_zero hh] at hLo
    omega
  obtain ⟨_, last, hLast, hAllowed, hRange, hNext⟩ := stoppingScale_verified hb hd hUn hdn hIndirect
  let result := selectBothRuns P choose sorted d last hd
  obtain ⟨hMarks, hSelect⟩ := fastSelectBothRuns_rates P hx hd hdn hHi hUn hRange
  refine ⟨last, result.out, ?_, hAllowed, hRange, hNext, hMarks, ?_⟩
  · change (chooseTargets P method choose sorted U).out = .finite result.out
    have hNo : ¬ directCase method n (wordBits n) U := hIndirect
    have hd' : 0 < PaperRates.loadParameter n U := hd
    have hStop : (stoppingScale method (PaperRates.loadParameter n U) U).out = some last := hLast
    rw [chooseTargets, ite_eq_right hNo, dite_eq_left hd']
    dsimp only
    rw [hStop]
  · have hStep := chooseTargets_indirect_steps P method choose sorted U hIndirect hd hLast
    have hEstimate := Estimate.estimate_steps_square_log P b hb (wordBits_bound n)
    have hWork : n + 1 ≤ work := by
      have hSquare : n + 1 ≤ (n + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact hSquare.trans (Nat.le_mul_of_pos_right _ hb)
    have hLog := (Nat.log2_le_self U).trans hUn
    have hFixed : (startDriver P method choose sorted).steps ≤ 1400 * work + result.steps := by
      change (Estimate.estimate P).steps + (chooseTargets P method choose sorted U).steps + 12 ≤ _
      change (Estimate.estimate P).steps ≤ 1216 * work at hEstimate
      change (chooseTargets P method choose sorted U).steps ≤ result.steps + 24 * (U.log2 + 1) + 96 at hStep
      omega
    have hReal : ((startDriver P method choose sorted).steps : ℝ) ≤ 1400 * ((n + 1) ^ 2 * b) + result.steps := by
      exact_mod_cast hFixed
    change _ ≤ 1400 * ((n + 1) ^ 2 * b) + 300000000000000000000 *
      PaperRates.selectBudget n b d (Real.sqrt d) (scale last)
    exact hReal.trans (add_le_add le_rfl hSelect)

end ConvexLean.StartWindows
