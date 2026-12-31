import ConvexLean.LocalStartRound
import ConvexLean.RayRank

/-! The first scale scans only nearby predecessors. Each pair looks up
    the gap immediately above its slope in the supplied sorted array. -/
noncomputable section
namespace ConvexLean.StartWindows

open ChainReplacement (Edge)
open Cost (Counted)
open Directions (edgeSlope)

variable {n : Nat}

def firstGap (sorted : Array ℝ) (incoming : ℝ) : Counted (Option ℝ) :=
  let loc := RayRank.probe sorted incoming
  let value := sorted[loc.out]?.map fun next => (incoming + next) / 2
  ⟨value, 24 * loc.steps + 16⟩

theorem firstGap_steps (sorted : Array ℝ) (incoming : ℝ) :
    (firstGap sorted incoming).steps ≤ 24 * (sorted.size.log2 + 1) + 16 := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (RayRank.probe_steps_le sorted incoming)) _

private theorem firstGap_rank (S : Finset ℝ) (incoming : ℝ) :
    (RayRank.probe (RayRank.sortedMarks S) incoming).out =
      ((S.sort (· ≤ ·)).filter (fun z => decide (z ≤ incoming))).length := by
  let xs := S.sort (· ≤ ·)
  let k := (xs.filter (fun z => decide (z ≤ incoming))).length
  have hSorted : xs.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  apply RayRank.binary_out
  · exact Nat.lt_log2_self
  · exact Nat.zero_le _
  · simpa [k, RayRank.sortedMarks, xs] using (List.length_filter_le (p := fun z => decide (z ≤ incoming)) xs)
  · intro i _ hi
    have hi' : i < xs.length := by simpa [RayRank.sortedMarks, xs] using hi
    have hi'' : i < (RayRank.sortedMarks S).size := by simpa using hi
    rw [← Array.getElem_eq_getD (h := hi'')]
    simpa [RayRank.sortedMarks, xs] using RayRank.sorted_getElem_le_iff hSorted incoming hi'

theorem firstGap_between (S : Finset ℝ) {incoming outgoing : ℝ} (hOut : outgoing ∈ S)
    (hStrict : incoming < outgoing) :
    ∃ cut, (firstGap (RayRank.sortedMarks S) incoming).out = some cut ∧
      incoming < cut ∧ cut < outgoing := by
  let xs := S.sort (· ≤ ·)
  let k := (xs.filter (fun z => decide (z ≤ incoming))).length
  have hSorted : xs.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hRead : ∀ i (hi : i < xs.length), xs[i] ≤ incoming ↔ i < k :=
    fun _ hi => RayRank.sorted_getElem_le_iff hSorted incoming hi
  have hLoc : (RayRank.probe (RayRank.sortedMarks S) incoming).out = k := firstGap_rank S incoming
  have hMem : outgoing ∈ xs := by simpa [xs] using hOut
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hMem
  have hkj : k ≤ j := le_of_not_gt (fun hjk => hStrict.not_ge (he ▸ (hRead j hj).mpr hjk))
  have hk : k < xs.length := hkj.trans_lt hj
  have above : incoming < xs[k] := lt_of_not_ge (fun h => (Nat.lt_irrefl k) ((hRead k hk).mp h))
  have below : xs[k] ≤ outgoing := by
    rw [← he]
    rcases Nat.eq_or_lt_of_le hkj with hEq | hLt
    · subst j
      exact le_rfl
    · exact List.pairwise_iff_getElem.mp hSorted _ _ hk hj hLt
  refine ⟨(incoming + xs[k]) / 2, ?_, by linarith, by linarith⟩
  simp only [firstGap]
  rw [hLoc]
  change (xs.toArray[k]?.map fun x => (incoming + x) / 2) = some ((incoming + xs[k]) / 2)
  have hGet : xs.toArray[k]? = some xs[k] :=
    Array.getElem?_eq_some_iff.mpr ⟨by simpa using hk, by simp⟩
  rw [hGet]
  rfl

theorem firstGap_characterize (S : Finset ℝ) {incoming cut : ℝ}
    (h : (firstGap (RayRank.sortedMarks S) incoming).out = some cut) :
    ∃ next ∈ S, incoming < next ∧ cut = (incoming + next) / 2 ∧
      ∀ v ∈ S, incoming < v → next ≤ v := by
  let xs := S.sort (· ≤ ·)
  let k := (xs.filter (fun z => decide (z ≤ incoming))).length
  have hSorted : xs.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hRead : ∀ i (hi : i < xs.length), xs[i] ≤ incoming ↔ i < k :=
    fun _ hi => RayRank.sorted_getElem_le_iff hSorted incoming hi
  have hLoc : (RayRank.probe (RayRank.sortedMarks S) incoming).out = k := firstGap_rank S incoming
  simp only [firstGap] at h
  rw [hLoc] at h
  change (xs.toArray[k]?.map fun x => (incoming + x) / 2) = some cut at h
  cases hGet : xs.toArray[k]? with
  | none => simp [hGet] at h
  | some next =>
    obtain ⟨hk, he⟩ := Array.getElem?_eq_some_iff.mp hGet
    have hk' : k < xs.length := by simpa using hk
    have he' : xs[k] = next := by simpa using he
    have hAbove : incoming < next := by
      rw [← he']
      exact lt_of_not_ge fun hn => (Nat.lt_irrefl k) ((hRead k hk').mp hn)
    have hIn : next ∈ xs := he' ▸ List.getElem_mem hk'
    have hMem : next ∈ S := by simpa [xs] using hIn
    have hCut : cut = (incoming + next) / 2 := by simpa [hGet, eq_comm] using h
    refine ⟨next, hMem, hAbove, hCut, ?_⟩
    intro v hv hV
    have hIn : v ∈ xs := by simpa [xs] using hv
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hIn
    have hjk : k ≤ j := le_of_not_gt fun hn => hV.not_ge (heq ▸ (hRead j hj).mpr hn)
    rw [← he', ← heq]
    rcases lt_or_eq_of_le hjk with hlt | hEq
    · exact List.pairwise_iff_getElem.mp hSorted _ _ hk' hj hlt
    · subst j; exact le_rfl

private def predecessor (p : Fin n) (width : Nat) (j : Fin (min width p.val)) : Fin n :=
  ⟨p.val - (j.val + 1), (Nat.sub_le _ _).trans_lt p.isLt⟩

private def initialRow (P : Input n) (sorted : Array ℝ) (width : Nat) (p : Fin n) :
    List (Fin (min width p.val)) → Counted (List (Mark n))
  | [] => ⟨[], 4⟩
  | j :: js =>
    let gap := firstGap sorted (edgeSlope P (predecessor p width j, p))
    let rest := initialRow P sorted width p js
    let out := match gap.out with
      | none => rest.out
      | some cut => ⟨p, cut⟩ :: rest.out
    ⟨out, gap.steps + rest.steps + 20⟩

private theorem initialRow_mem (P : Input n) (sorted : Array ℝ) (width : Nat) (p : Fin n)
    (js : List (Fin (min width p.val))) {j : Fin (min width p.val)} {cut : ℝ}
    (hj : j ∈ js) (hc : (firstGap sorted (edgeSlope P (predecessor p width j, p))).out = some cut) :
    ⟨p, cut⟩ ∈ (initialRow P sorted width p js).out := by
  induction js with
  | nil => simp at hj
  | cons k ks ih =>
    rcases List.mem_cons.mp hj with rfl | h
    · simp [initialRow, hc]
    · have hh := ih h
      cases hk : (firstGap sorted (edgeSlope P (predecessor p width k, p))).out <;>
        simp [initialRow, hk, hh]

private theorem initialRow_length (P : Input n) (sorted : Array ℝ) (width : Nat) (p : Fin n)
    (js : List (Fin (min width p.val))) : (initialRow P sorted width p js).out.length ≤ js.length := by
  induction js with
  | nil => simp [initialRow]
  | cons k ks ih =>
    cases hk : (firstGap sorted (edgeSlope P (predecessor p width k, p))).out <;>
      simp only [initialRow, hk, List.length_cons] <;> omega

private theorem initialRow_steps (P : Input n) (sorted : Array ℝ) (width : Nat) (p : Fin n)
    (js : List (Fin (min width p.val))) :
    (initialRow P sorted width p js).steps ≤ (24 * (sorted.size.log2 + 1) + 36) * js.length + 4 := by
  induction js with
  | nil => simp [initialRow]
  | cons k ks ih =>
    have hk := firstGap_steps sorted (edgeSlope P (predecessor p width k, p))
    rw [List.length_cons, Nat.mul_succ]
    change (firstGap sorted (edgeSlope P (predecessor p width k, p))).steps +
      (initialRow P sorted width p ks).steps + 20 ≤ _
    calc
      _ ≤ (24 * (sorted.size.log2 + 1) + 16) +
          ((24 * (sorted.size.log2 + 1) + 36) * ks.length + 4) + 20 :=
        Nat.add_le_add_right (Nat.add_le_add hk ih) _
      _ = _ := by ring

private def initialRows (P : Input n) (sorted : Array ℝ) (width : Nat) :
    List (Fin n) → Counted (List (Mark n))
  | [] => ⟨[], 4⟩
  | p :: ps =>
    let size := min width p.val
    let row := initialRow P sorted width p (List.finRange size)
    let rest := initialRows P sorted width ps
    ⟨row.out ++ rest.out, row.steps + rest.steps + 20 * size + 12⟩

def initialMarks (P : Input n) (sorted : Array ℝ) (width : Nat) : Counted (List (Mark n)) :=
  let run := initialRows P sorted width (List.finRange n)
  ⟨run.out, run.steps + 12 * n + 12⟩

private theorem initialRow_source (P : Input n) (sorted : Array ℝ) (width : Nat) (p : Fin n)
    (js : List (Fin (min width p.val))) {mark : Mark n}
    (hm : mark ∈ (initialRow P sorted width p js).out) :
    ∃ j : Fin (min width p.val), mark.point = p ∧
      (firstGap sorted (edgeSlope P (predecessor p width j,p))).out = some mark.slope := by
  induction js with
  | nil => simp [initialRow] at hm
  | cons j js ih =>
    cases he : (firstGap sorted (edgeSlope P (predecessor p width j,p))).out with
    | none =>
      apply ih
      simpa only [initialRow,he] using hm
    | some s =>
      simp only [initialRow,he,List.mem_cons] at hm
      rcases hm with rfl | hs
      · exact ⟨j,rfl,he⟩
      · exact ih hs

private theorem initialRows_source (P : Input n) (sorted : Array ℝ) (width : Nat) (ps : List (Fin n))
    {mark : Mark n} (hm : mark ∈ (initialRows P sorted width ps).out) :
    ∃ p : Fin n, ∃ j : Fin (min width p.val), mark.point = p ∧
      (firstGap sorted (edgeSlope P (predecessor p width j,p))).out = some mark.slope := by
  induction ps with
  | nil => simp [initialRows] at hm
  | cons p ps ih =>
    simp only [initialRows,List.mem_append] at hm
    rcases hm with h | h
    · obtain ⟨j,hPoint,hGap⟩ := initialRow_source P sorted width p _ h
      exact ⟨p,j,hPoint,hGap⟩
    · exact ih h

theorem initialMark_source (P : Input n) (sorted : Array ℝ) (width : Nat) {mark : Mark n}
    (hm : mark ∈ (initialMarks P sorted width).out) :
    ∃ e : Edge n, e.1 ≠ e.2 ∧ e.2 = mark.point ∧
      (firstGap sorted (edgeSlope P e)).out = some mark.slope := by
  obtain ⟨p,j,hPoint,hGap⟩ := initialRows_source P sorted width (List.finRange n) hm
  refine ⟨(predecessor p width j,p),?_,hPoint.symm,hGap⟩
  intro he
  have he' := congrArg Fin.val he
  change p.val-(j.val+1) = p.val at he'
  have hJ := j.isLt.trans_le (Nat.min_le_right width p.val)
  omega

private theorem initialRows_mem (P : Input n) (sorted : Array ℝ) (width : Nat) (ps : List (Fin n))
    {p : Fin n} {mark : Mark n} (hp : p ∈ ps)
    (hMarked : mark ∈ (initialRow P sorted width p (List.finRange (min width p.val))).out) :
    mark ∈ (initialRows P sorted width ps).out := by
  induction ps with
  | nil => simp at hp
  | cons x xs ih =>
    rw [initialRows, List.mem_append]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl hMarked
    · exact Or.inr (ih hp)

theorem initialMarks_between (P : Input n) (S : Finset ℝ) (width : Nat) {u p v : Fin n}
    (hOrder : u.val < p.val) (hNearby : p.val ≤ u.val + width)
    (hOut : edgeSlope P (p, v) ∈ S) (hStrict : edgeSlope P (u, p) < edgeSlope P (p, v)) :
    ∃ mark ∈ (initialMarks P (RayRank.sortedMarks S) width).out, mark.point = p ∧
      edgeSlope P (u, p) < mark.slope ∧ mark.slope < edgeSlope P (p, v) := by
  let j : Fin (min width p.val) := ⟨p.val - u.val - 1, by omega⟩
  have hup : predecessor p width j = u := by
    apply Fin.ext
    change p.val - (p.val - u.val - 1 + 1) = u.val
    omega
  obtain ⟨cut, hCut, hLow, hHigh⟩ := firstGap_between S hOut hStrict
  let mark : Mark n := ⟨p, cut⟩
  have hGap : (firstGap (RayRank.sortedMarks S) (edgeSlope P (predecessor p width j, p))).out = some cut := by
    rwa [hup]
  have hIn := initialRow_mem P (RayRank.sortedMarks S) width p _ (List.mem_finRange j) hGap
  exact ⟨mark, initialRows_mem P _ _ _ (List.mem_finRange p) hIn, rfl, hLow, hHigh⟩

private theorem initialRows_bounds (P : Input n) (sorted : Array ℝ) (width : Nat) (ps : List (Fin n)) :
    (initialRows P sorted width ps).out.length ≤ width * ps.length ∧
      (initialRows P sorted width ps).steps ≤ ((24 * (sorted.size.log2 + 1) + 56) * width + 16) * ps.length + 4 := by
  induction ps with
  | nil => simp [initialRows]
  | cons p ps ih =>
    let k := min width p.val
    let row := initialRow P sorted width p (List.finRange k)
    have hk : k ≤ width := Nat.min_le_left _ _
    have hCount : row.out.length ≤ k := by simpa [row] using initialRow_length P sorted width p (List.finRange k)
    have hSteps : row.steps ≤ (24 * (sorted.size.log2 + 1) + 36) * k + 4 := by
      simpa [row] using initialRow_steps P sorted width p (List.finRange k)
    have hRow : row.steps + 20 * k + 12 ≤ (24 * (sorted.size.log2 + 1) + 56) * width + 16 := calc
      _ ≤ ((24 * (sorted.size.log2 + 1) + 36) * k + 4) + 20 * k + 12 := by omega
      _ = (24 * (sorted.size.log2 + 1) + 56) * k + 16 := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _
    simp only [initialRows, List.length_append, List.length_cons, Nat.mul_succ]
    change row.out.length + (initialRows P sorted width ps).out.length ≤ _ ∧
      row.steps + (initialRows P sorted width ps).steps + 20 * k + 12 ≤ _
    refine ⟨by omega, ?_⟩
    calc
      _ = (row.steps + 20 * k + 12) + (initialRows P sorted width ps).steps := by omega
      _ ≤ ((24 * (sorted.size.log2 + 1) + 56) * width + 16) +
          (((24 * (sorted.size.log2 + 1) + 56) * width + 16) * ps.length + 4) := Nat.add_le_add hRow ih.2
      _ = _ := by ring

theorem initialMarks_bounds (P : Input n) (sorted : Array ℝ) (width : Nat) :
    (initialMarks P sorted width).out.length ≤ width * n ∧
      (initialMarks P sorted width).steps ≤ ((24 * (sorted.size.log2 + 1) + 56) * width + 28) * n + 16 := by
  obtain ⟨hLength, hCost⟩ := initialRows_bounds P sorted width (List.finRange n)
  rw [List.length_finRange] at hLength hCost
  refine ⟨hLength, ?_⟩
  calc
    _ ≤ ((24 * (sorted.size.log2 + 1) + 56) * width + 16) * n + 4 + 12 * n + 12 := by
      exact Nat.add_le_add_right (Nat.add_le_add_right hCost _) _
    _ = _ := by ring

private def initialRowWith (gap : Edge n → Counted (Option ℝ)) (width : Nat) (p : Fin n) :
    List (Fin (min width p.val)) → Counted (List (Mark n))
  | [] => ⟨[], 4⟩
  | j :: js =>
    let cut := gap (predecessor p width j, p)
    let rest := initialRowWith gap width p js
    let out := match cut.out with
      | none => rest.out
      | some s => ⟨p, s⟩ :: rest.out
    ⟨out, cut.steps + rest.steps + 20⟩

private def initialRowsWith (gap : Edge n → Counted (Option ℝ)) (width : Nat) :
    List (Fin n) → Counted (List (Mark n))
  | [] => ⟨[], 4⟩
  | p :: ps =>
    let size := min width p.val
    let row := initialRowWith gap width p (List.finRange size)
    let rest := initialRowsWith gap width ps
    ⟨row.out ++ rest.out, row.steps + rest.steps + 20 * size + 12⟩

/-- Generate the initial marks using a gap lookup that receives the two ranked endpoints. -/
def initialMarksWith (gap : Edge n → Counted (Option ℝ)) (width : Nat) : Counted (List (Mark n)) :=
  let run := initialRowsWith gap width (List.finRange n)
  ⟨run.out, run.steps + 12 * n + 12⟩

theorem initialMarksWith_out (P : Input n) (sorted : Array ℝ) (gap : Edge n → Counted (Option ℝ))
    (width : Nat) (hGap : ∀ e, (gap e).out = (firstGap sorted (edgeSlope P e)).out) :
    (initialMarksWith gap width).out = (initialMarks P sorted width).out := by
  have hRow (p : Fin n) (js : List (Fin (min width p.val))) :
      (initialRowWith gap width p js).out = (initialRow P sorted width p js).out := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [initialRowWith, initialRow, hGap, ih]
  have hRows (ps : List (Fin n)) :
      (initialRowsWith gap width ps).out = (initialRows P sorted width ps).out := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [initialRowsWith, initialRows, hRow, ih]
  exact hRows (List.finRange n)

theorem initialMarksWith_steps (gap : Edge n → Counted (Option ℝ)) (width bound : Nat)
    (hGap : ∀ e, (gap e).steps ≤ bound) :
    (initialMarksWith gap width).steps ≤ ((bound + 40) * min width n + 28) * n + 16 := by
  have hRow (p : Fin n) (js : List (Fin (min width p.val))) :
      (initialRowWith gap width p js).steps ≤ (bound + 20) * js.length + 4 := by
    induction js with
    | nil => simp [initialRowWith]
    | cons j js ih =>
      have h := hGap (predecessor p width j, p)
      simp only [initialRowWith, List.length_cons, Nat.mul_succ]
      omega
  have hRows (ps : List (Fin n)) :
      (initialRowsWith gap width ps).steps ≤ ((bound + 40) * min width n + 16) * ps.length + 4 := by
    induction ps with
    | nil => simp [initialRowsWith]
    | cons p ps ih =>
      let k := min width p.val
      have hK : k ≤ min width n := min_le_min_left _ p.isLt.le
      have h := hRow p (List.finRange k)
      rw [List.length_finRange] at h
      have hLocal : (initialRowWith gap width p (List.finRange k)).steps + 20 * k + 12 ≤
          (bound + 40) * min width n + 16 := calc
        _ ≤ (bound + 20) * k + 4 + 20 * k + 12 := by omega
        _ = (bound + 40) * k + 16 := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left (bound + 40) hK) _
      change (initialRowWith gap width p (List.finRange k)).steps +
        (initialRowsWith gap width ps).steps + 20 * k + 12 ≤ _
      rw [List.length_cons, Nat.mul_succ]
      omega
  have h := hRows (List.finRange n)
  rw [List.length_finRange, Nat.add_mul] at h
  change (initialRowsWith gap width (List.finRange n)).steps + 12 * n + 12 ≤ _
  rw [Nat.add_mul]
  omega

end ConvexLean.StartWindows

namespace ConvexLean.StartWindows

open Cost (Counted)
open ChainReplacement (Edge)

variable {n : ℕ} {A : Type}

private def initialPayloadRow (gap : Edge n → Counted (Option A)) (width : ℕ) (p : Fin n) :
    List (Fin (min width p.val)) → Counted (List A)
  | [] => ⟨[], 4⟩
  | j :: js =>
    let cut := gap (predecessor p width j, p)
    let rest := initialPayloadRow gap width p js
    let first := match cut.out with
      | none => rest.out
      | some a => a :: rest.out
    ⟨first, cut.steps + rest.steps + 20⟩

private def initialPayloadRows (gap : Edge n → Counted (Option A)) (width : ℕ) :
    List (Fin n) → Counted (List A)
  | [] => ⟨[], 4⟩
  | p :: ps =>
    let size := min width p.val
    let row := initialPayloadRow gap width p (List.finRange size)
    let rest := initialPayloadRows gap width ps
    ⟨row.out ++ rest.out, row.steps + rest.steps + 20 * size + 12⟩

/-- The same predecessor scan with a payload for each successful gap lookup. -/
def initialPayload (gap : Edge n → Counted (Option A)) (width : ℕ) : Counted (List A) :=
  let result := initialPayloadRows gap width (List.finRange n)
  ⟨result.out, result.steps + 12 * n + 12⟩

theorem initialPayload_ref (f : A → Mark n) (gap : Edge n → Counted (Option A))
    (oldGap : Edge n → Counted (Option ℝ)) (width : ℕ)
    (h : ∀ e, (gap e).out.map f = (oldGap e).out.map (Mark.mk e.2) ∧ (gap e).steps ≤ (oldGap e).steps) :
    (initialPayload gap width).out.map f = (initialMarksWith oldGap width).out ∧
      (initialPayload gap width).steps ≤ (initialMarksWith oldGap width).steps := by
  have hRow (p : Fin n) (js : List (Fin (min width p.val))) :
      (initialPayloadRow gap width p js).out.map f = (initialRowWith oldGap width p js).out ∧
        (initialPayloadRow gap width p js).steps ≤ (initialRowWith oldGap width p js).steps := by
    induction js with
    | nil => exact ⟨rfl, le_rfl⟩
    | cons j js ih =>
      let e : Edge n := (predecessor p width j, p)
      have ⟨hOut, hFee⟩ := h e
      constructor
      · simp only [initialPayloadRow, initialRowWith, ← show e = (predecessor p width j, p) from rfl]
        cases ha : (gap e).out <;> cases hb : (oldGap e).out <;> simp_all
        rfl
      · change (gap e).steps + (initialPayloadRow gap width p js).steps + 20 ≤
          (oldGap e).steps + (initialRowWith oldGap width p js).steps + 20
        exact Nat.add_le_add_right (Nat.add_le_add hFee ih.2) 20
  have hRows (ps : List (Fin n)) :
      (initialPayloadRows gap width ps).out.map f = (initialRowsWith oldGap width ps).out ∧
        (initialPayloadRows gap width ps).steps ≤ (initialRowsWith oldGap width ps).steps := by
    induction ps with
    | nil => exact ⟨rfl, le_rfl⟩
    | cons p ps ih =>
      obtain ⟨hOut, hFee⟩ := hRow p (List.finRange (min width p.val))
      simp only [initialPayloadRows, initialRowsWith, List.map_append, hOut, ih.1, true_and]
      have hTail := ih.2
      omega
  have ⟨hOut, hFee⟩ := hRows (List.finRange n)
  exact ⟨hOut, Nat.add_le_add_right (Nat.add_le_add_right hFee _) _⟩

end ConvexLean.StartWindows
