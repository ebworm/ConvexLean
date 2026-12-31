import ConvexLean.SparseCutRuns

/-! Compact port addresses. Each cut owns one segment of its emitted
    auxiliary node IDs. The segment starts are written once in a dyadic
    address array, so a tagged port is decoded by two word-index lookups. -/

namespace ConvexLean.CutSchedule.SparsePortOffsets

open Cost (Counted)
open DyadicCuts SparseCutRuns

def depth {H : ℕ} (i : CutIndex H) : ℕ := H-(i.1.val+1)

def slot {H : ℕ} (i : CutIndex H) : ℕ := 2 ^ depth i+i.2.val

def shiftSlot {H : ℕ} (i : CutIndex H) : ℕ := (1 <<< depth i)+i.2.val

@[csimp] theorem slot_eq_shiftSlot : @slot = @shiftSlot := by
  funext H i
  simp [slot,shiftSlot,Nat.shiftLeft_eq]

theorem slot_lt {H : ℕ} (i : CutIndex H) : slot i < 2 ^ H := by
  have hBlock : i.2.val < 2 ^ depth i := i.2.isLt
  have hHeight : depth i+1 ≤ H := by
    have hi := i.1.isLt
    unfold depth
    omega
  have hPow : (2 : ℕ)^(depth i+1) ≤ 2^H := Nat.pow_le_pow_right (by decide) hHeight
  rw [Nat.pow_succ] at hPow
  unfold slot
  omega

private theorem slot_log {H : ℕ} (i : CutIndex H) : (slot i).log2 = depth i := by
  have hBlock : i.2.val < 2 ^ depth i := i.2.isLt
  have hLow : 2 ^ depth i ≤ slot i := Nat.le_add_right .. 
  have hPos : 0 < slot i := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hLow
  have hHigh : slot i < 2 ^ (depth i+1) := by
    rw [Nat.pow_succ]
    unfold slot
    omega
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hPos.ne').mpr hHigh))
    ((Nat.le_log2 hPos.ne').mpr hLow)

theorem slot_injective {H : ℕ} : Function.Injective (slot : CutIndex H → ℕ) := by
  intro i j h
  have hD : depth i = depth j := (slot_log i).symm.trans ((congrArg Nat.log2 h).trans (slot_log j))
  have hi := i.1.isLt
  have hj := j.1.isLt
  have ht : i.1.val = j.1.val := by unfold depth at hD; omega
  obtain ⟨a,p⟩ := i
  obtain ⟨b,q⟩ := j
  have he : a = b := Fin.ext ht
  subst b
  have hPQ : p.val = q.val := by
    change 2 ^ (H-(a.val+1))+p.val = 2 ^ (H-(a.val+1))+q.val at h
    omega
  cases Fin.ext hPQ
  rfl

structure Segment where
  base : ℕ
  size : ℕ
  deriving DecidableEq

structure Layout where
  total : ℕ
  segments : Array (Option Segment)

def fill {H : ℕ} : List (Result H) → ℕ → Array (Option Segment) → Counted Layout
  | [], cursor, segments => ⟨⟨cursor,segments⟩,4⟩
  | r :: rs, cursor, segments =>
    let count := r.runtime.store.size
    let tail := fill rs (cursor+count) segments
    ⟨⟨tail.out.total,tail.out.segments.setIfInBounds (slot r.cut) (some ⟨cursor,count⟩)⟩,
      tail.steps+16⟩

def build {H : ℕ} (runs : List (Result H)) : Counted Layout :=
  let placed := fill runs 0 (Array.replicate (2^H) none)
  ⟨placed.out,placed.steps+4*2^H+4⟩

def segment {H : ℕ} (layout : Layout) (i : CutIndex H) : Option Segment :=
  layout.segments.getD (slot i) none

def address {H : ℕ} (layout : Layout) (p : Port H) : Option ℕ := do
  let s ← segment layout p.cut
  if p.id < s.size then some (s.base+p.id) else none

def reference {H : ℕ} (target : CutIndex H) : List (Result H) → ℕ → Option Segment
  | [], _ => none
  | r :: rs, cursor =>
    if r.cut = target then some ⟨cursor,r.runtime.store.size⟩
    else reference target rs (cursor+r.runtime.store.size)

theorem fill_steps {H : ℕ} (runs : List (Result H)) (cursor : ℕ) (a : Array (Option Segment)) :
    (fill runs cursor a).steps = 16*runs.length+4 := by
  induction runs generalizing cursor with
  | nil => rfl
  | cons r rs ih => simp only [fill,ih,List.length_cons,Nat.mul_succ]

theorem fill_total {H : ℕ} (runs : List (Result H)) (cursor : ℕ) (a : Array (Option Segment)) :
    (fill runs cursor a).out.total = cursor + (runs.map (fun r => r.runtime.store.size)).sum := by
  induction runs generalizing cursor with
  | nil => simp [fill]
  | cons r rs ih => simp [fill,ih,Nat.add_assoc]

theorem fill_size {H : ℕ} (runs : List (Result H)) (cursor : ℕ) (a : Array (Option Segment)) :
    (fill runs cursor a).out.segments.size = a.size := by
  induction runs generalizing cursor with
  | nil => rfl
  | cons r rs ih => simp [fill,ih]

theorem fill_segment {H : ℕ} (runs : List (Result H)) (cursor : ℕ) (a : Array (Option Segment))
    (i : CutIndex H) (hi : slot i < a.size) :
    segment (fill runs cursor a).out i = (reference i runs cursor).or (a.getD (slot i) none) := by
  induction runs generalizing cursor with
  | nil => rfl
  | cons r rs ih =>
    let tail := fill rs (cursor+r.runtime.store.size) a
    have ht : slot i < tail.out.segments.size := by rw [fill_size]; exact hi
    have hu : slot i < (tail.out.segments.setIfInBounds (slot r.cut)
      (some ⟨cursor,r.runtime.store.size⟩)).size := by simpa using ht
    change (tail.out.segments.setIfInBounds (slot r.cut) (some ⟨cursor,r.runtime.store.size⟩)).getD (slot i) none = _
    rw [← Array.getElem_eq_getD (h := hu)]
    by_cases h : r.cut = i
    · rw [Array.getElem_setIfInBounds]
      simp [reference,h]
      exact ht
    · have hNe : slot r.cut ≠ slot i := fun he => h (slot_injective he)
      rw [Array.getElem_setIfInBounds_ne ht hNe, Array.getElem_eq_getD (h := ht)]
      simpa only [segment,tail,reference, ite_eq_right h] using ih (cursor+r.runtime.store.size)

theorem build_segment {H : ℕ} (runs : List (Result H)) (i : CutIndex H) :
    segment (build runs).out i = reference i runs 0 := by
  unfold build
  rw [fill_segment runs 0 _ i (by simpa using slot_lt i)]
  have hNone : (Array.replicate (2^H) (none : Option Segment)).getD (slot i) none = none := by
    rw [← Array.getElem_eq_getD (h := by simpa using slot_lt i)]
    simp
  rw [hNone]
  cases reference i runs 0 <;> rfl

theorem build_steps {H : ℕ} (runs : List (Result H)) :
    (build runs).steps = 16*runs.length+4*2^H+8 := by
  simp only [build,fill_steps]
  omega

theorem reference_range {H : ℕ} {runs : List (Result H)} {cursor : ℕ} {i : CutIndex H} {s : Segment}
    (h : reference i runs cursor = some s) :
    cursor ≤ s.base ∧ s.base+s.size ≤ cursor+(runs.map fun r => r.runtime.store.size).sum := by
  induction runs generalizing cursor with
  | nil => simp [reference] at h
  | cons r rs ih =>
    by_cases he : r.cut = i
    · have hs : s = ⟨cursor,r.runtime.store.size⟩ := by simpa [reference,he] using h.symm
      subst s
      simp
    · obtain ⟨hLo,hHi⟩ := ih (cursor := cursor+r.runtime.store.size) (by simpa [reference,he] using h)
      simp only [List.map_cons,List.sum_cons]
      omega

theorem reference_disjoint {H : ℕ} {runs : List (Result H)} {cursor : ℕ} {i j : CutIndex H}
    {s t : Segment} (hNe : i ≠ j) (hs : reference i runs cursor = some s)
    (ht : reference j runs cursor = some t) : s.base+s.size ≤ t.base ∨ t.base+t.size ≤ s.base := by
  induction runs generalizing cursor with
  | nil => simp [reference] at hs
  | cons r rs ih =>
    by_cases hi : r.cut = i
    · have hj : r.cut ≠ j := hi ▸ hNe
      have e : s = ⟨cursor,r.runtime.store.size⟩ := by simpa [reference,hi] using hs.symm
      subst s
      exact Or.inl (reference_range (runs := rs) (cursor := cursor+r.runtime.store.size)
        (i := j) (by simpa [reference,hj] using ht)).1
    · by_cases hj : r.cut = j
      · have e : t = ⟨cursor,r.runtime.store.size⟩ := by simpa [reference,hj] using ht.symm
        subst t
        exact Or.inr (reference_range (runs := rs) (cursor := cursor+r.runtime.store.size)
          (i := i) (by simpa [reference,hi] using hs)).1
      · exact ih (cursor := cursor+r.runtime.store.size) (by simpa [reference,hi] using hs)
          (by simpa [reference,hj] using ht)

theorem reference_exists {H : ℕ} {runs : List (Result H)} {cursor : ℕ} {i : CutIndex H}
    (h : i ∈ runs.map Result.cut) : ∃ s, reference i runs cursor = some s := by
  induction runs generalizing cursor with
  | nil => simp at h
  | cons r rs ih =>
    by_cases hi : r.cut = i
    · exact ⟨⟨cursor,r.runtime.store.size⟩,by simp [reference,hi]⟩
    · have hTail : i ∈ rs.map Result.cut := by simpa [Ne.symm hi] using h
      obtain ⟨s,hs⟩ := ih (cursor := cursor+r.runtime.store.size) hTail
      exact ⟨s, by simpa [reference,hi] using hs⟩

theorem reference_size {H : ℕ} (tables : CutIndex H → Arrays) {cuts : List (CutIndex H)} {cursor : ℕ}
    {i : CutIndex H} {s : Segment} (h : reference i (run tables cuts).out cursor = some s) :
    s.size = (OfflineTimeTree.runCut (tables i)).out.store.size := by
  induction cuts generalizing cursor with
  | nil => simp [run,reference] at h
  | cons j js ih =>
    by_cases he : j = i
    · have hS : s = ⟨cursor,(OfflineTimeTree.runCut (tables j)).out.store.size⟩ := by
        simpa [run,reference,he] using h.symm
      rw [hS,he]
    · exact ih (cursor := cursor+(OfflineTimeTree.runCut (tables j)).out.store.size)
        (by simpa [run,reference,he] using h)

theorem build_address_valid {H : ℕ} {runs : List (Result H)} {p : Port H} {i : ℕ}
    (h : address (build runs).out p = some i) : i < (build runs).out.total := by
  unfold address at h
  obtain ⟨s,hs,hI⟩ := Option.bind_eq_some_iff.mp h
  rw [build_segment] at hs
  split at hI
  · rename_i hWithin
    have hr := (reference_range hs).2
    have he : i = s.base + p.id := Option.some.inj hI.symm
    rw [he]
    change s.base+p.id < (fill runs 0 (Array.replicate (2^H) none)).out.total
    rw [fill_total]
    omega
  · cases hI

theorem build_address_injective {H : ℕ} {runs : List (Result H)} {p q : Port H} {i : ℕ}
    (hp : address (build runs).out p = some i) (hq : address (build runs).out q = some i) : p = q := by
  unfold address at hp hq
  obtain ⟨s,hs,hI⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨t,ht,hJ⟩ := Option.bind_eq_some_iff.mp hq
  rw [build_segment] at hs ht
  split at hI
  · rename_i hP
    split at hJ
    · rename_i hQ
      have he := Option.some.inj (hI.trans hJ.symm)
      by_cases hCut : p.cut = q.cut
      · have e : s = t := Option.some.inj ((hCut ▸ hs).symm.trans ht)
        subst t
        have hId : p.id = q.id := Nat.add_left_cancel he
        cases p
        cases q
        simp_all
      · obtain hBefore | hAfter := reference_disjoint hCut hs ht
        · omega
        · omega
    · cases hJ
  · cases hI

theorem build_address_some {H : ℕ} (tables : CutIndex H → Arrays) (cuts : List (CutIndex H))
    {p : Port H} (hp : p.cut ∈ cuts) (hId : p.id < (OfflineTimeTree.runCut (tables p.cut)).out.store.size) :
    (address (build (run tables cuts).out).out p).isSome := by
  have hMem : p.cut ∈ (run tables cuts).out.map Result.cut := by
    apply List.mem_map.mpr
    exact ⟨⟨p.cut,(OfflineTimeTree.runCut (tables p.cut)).out⟩,(run_mem tables).mpr ⟨hp,rfl⟩,rfl⟩
  obtain ⟨s,hs⟩ := reference_exists (cursor := 0) hMem
  have hi : p.id < s.size := (reference_size tables hs).symm ▸ hId
  rw [address, build_segment,hs]
  simp [hi]

end ConvexLean.CutSchedule.SparsePortOffsets
