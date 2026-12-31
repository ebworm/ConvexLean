import ConvexLean.VisibleOffset

/-! Measured accumulation of per-cut suffix counts into a dense terrain
    array. Padded right positions cannot modify any real vertex. -/

namespace ConvexLean.CutSchedule.VisibleHierarchy

open Cost (Counted)
open DyadicCuts
open scoped BigOperators

def cutList (H : ℕ) : List (CutIndex H) :=
  (List.finRange H).flatMap fun h =>
    (List.finRange (2 ^ (H-(h.val+1)))).map fun j => ⟨h,j⟩

theorem cutList_mem {H : ℕ} (i : CutIndex H) : i ∈ cutList H := by
  exact List.mem_flatMap.mpr ⟨i.1, List.mem_finRange _, List.mem_map.mpr ⟨i.2, List.mem_finRange _, rfl⟩⟩

theorem cutList_nodup (H : ℕ) : (cutList H).Nodup := by
  change (cutList H).Pairwise (· ≠ ·)
  rw [cutList, List.flatMap_def, List.pairwise_flatten]
  constructor
  · intro block hBlock
    obtain ⟨h, _, rfl⟩ := List.mem_map.mp hBlock
    apply List.Nodup.map
    · intro a b h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · exact List.nodup_finRange _
  · rw [List.pairwise_map]
    apply (List.nodup_finRange H).imp
    intro h k hNe a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact fun e => hNe (congrArg Sigma.fst e)

def addRows (origin : ℕ) : List (ℕ × ℕ) → Array ℕ → Counted (Array ℕ)
  | [], acc => ⟨acc,4⟩
  | (y,c) :: rows, acc =>
    let rest := addRows origin rows (acc.modify (origin+y) (·+c))
    ⟨rest.out,rest.steps+12⟩

def weight (origin y : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  (rows.map fun p => if origin+p.1 = y then p.2 else 0).sum

theorem addRows_steps (origin : ℕ) (rows : List (ℕ × ℕ)) (acc : Array ℕ) :
    (addRows origin rows acc).steps = 12 * rows.length + 4 := by
  induction rows generalizing acc with
  | nil => rfl
  | cons a rows ih => cases a; simp [addRows, ih, Nat.mul_succ]

theorem addRows_size (origin : ℕ) (rows : List (ℕ × ℕ)) (acc : Array ℕ) :
    (addRows origin rows acc).out.size = acc.size := by
  induction rows generalizing acc with
  | nil => rfl
  | cons a rows ih => cases a; simp [addRows, ih]

theorem addRows_get (origin : ℕ) (rows : List (ℕ × ℕ)) (acc : Array ℕ) {y : ℕ} (hy : y < acc.size) :
    (addRows origin rows acc).out.getD y 0 = acc.getD y 0 + weight origin y rows := by
  induction rows generalizing acc with
  | nil => simp [addRows,weight]
  | cons a rows ih =>
    obtain ⟨z,c⟩ := a
    let after := acc.modify (origin+z) (·+c)
    have hy' : y < after.size := by simpa [after] using hy
    have he : after.getD y 0 = acc.getD y 0 + (if origin+z = y then c else 0) := by
      rw [← Array.getElem_eq_getD (h := hy'), ← Array.getElem_eq_getD (h := hy)]
      unfold after
      rw [Array.getElem_modify]
      split <;> simp_all
    change (addRows origin rows after).out.getD y 0 = _
    rw [ih after hy', he]
    simp only [weight, List.map_cons, List.sum_cons, Nat.add_assoc]

def gather {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n) :
    List (CutIndex H) → Array ℕ → Counted (Array ℕ)
  | [], acc => ⟨acc,4⟩
  | i :: is, acc =>
    let answer := VisibleSweep.run (tables i) (VisibleOffset.localFirst i first)
    let accum := addRows (base i+side i) answer.out acc
    let rest := gather tables first is accum.out
    ⟨rest.out,answer.steps+accum.steps+rest.steps+8⟩

def run {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n) : Counted (Array ℕ) :=
  let ans := gather tables first (cutList H) (Array.replicate n 0)
  ⟨ans.out,ans.steps + 4*n+4⟩

theorem gather_get {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (cuts : List (CutIndex H)) (acc : Array ℕ) {y : ℕ} (hy : y < acc.size) :
    (gather tables first cuts acc).out.getD y 0 = acc.getD y 0 +
      (cuts.map fun i => weight (base i+side i) y
        (VisibleSweep.run (tables i) (VisibleOffset.localFirst i first)).out).sum := by
  induction cuts generalizing acc with
  | nil => simp [gather]
  | cons i is ih =>
    let answer := VisibleSweep.run (tables i) (VisibleOffset.localFirst i first)
    let next := addRows (base i+side i) answer.out acc
    have hNext : y < next.out.size := by simpa [next,addRows_size] using hy
    change (gather tables first is next.out).out.getD y 0 = _
    rw [ih next.out hNext, addRows_get _ _ _ hy]
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc, answer]

theorem run_get {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n) (y : Fin n) :
    (run tables first).out.getD y.val 0 =
      ∑ i, weight (base i+side i) y.val (VisibleSweep.run (tables i) (VisibleOffset.localFirst i first)).out := by
  have hy : y.val < (Array.replicate n (0 : ℕ)).size := by simp
  have hRep : (Array.replicate n (0 : ℕ)).getD y.val 0 = 0 := by
    rw [← Array.getElem_eq_getD (h := hy)]
    simp
  simp only [run,gather_get tables first _ _ hy,hRep,Nat.zero_add]
  rw [← List.sum_toFinset _ (cutList_nodup H)]
  have hAll : (cutList H).toFinset = Finset.univ := by
    ext i
    simp [cutList_mem]
  rw [hAll]

private theorem weight_zero_of_absent {origin y : ℕ} {rows : List (ℕ × ℕ)}
    (h : ∀ p ∈ rows, origin+p.1 ≠ y) : weight origin y rows = 0 := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    have he := h p (by simp)
    have hn (q) (hq : q ∈ ps) := h q (List.mem_cons_of_mem _ hq)
    change (if origin+p.1 = y then p.2 else 0) + weight origin y ps = 0
    rw [ite_eq_right he, ih hn]

private theorem weight_of_member {origin : ℕ} {p : ℕ × ℕ} {rows : List (ℕ × ℕ)}
    (hSort : rows.Pairwise (fun a b => a.1 < b.1)) (hp : p ∈ rows) :
    weight origin (origin+p.1) rows = p.2 := by
  induction rows with
  | nil => simp at hp
  | cons q rows ih =>
    obtain ⟨hQ,hTail⟩ := List.pairwise_cons.mp hSort
    rcases List.mem_cons.mp hp with he | hp
    · subst q
      have hWeight : weight origin (origin+p.1) rows = 0 :=
        weight_zero_of_absent fun a ha he => (hQ a ha).ne (Nat.add_left_cancel he).symm
      change (if origin+p.1 = origin+p.1 then p.2 else 0) + weight origin (origin+p.1) rows = _
      rw [ite_eq_left rfl, hWeight, Nat.add_zero]
    · have he : origin+q.1 ≠ origin+p.1 := fun e => (hQ p hp).ne (Nat.add_left_cancel e)
      change (if origin+q.1 = origin+p.1 then q.2 else 0) + weight origin (origin+p.1) rows = _
      rw [ite_eq_right he, ih hTail hp, Nat.zero_add]

open OrderedGraph in
theorem cut_weight {n H : ℕ} {A : Arrays} (G : OrderedGraph (Fin n)) (hX : G.Capped)
    (i : CutIndex H) (hSide : A.side = side i) (hA : Offset.Models G.padNat (base i) A)
    (hG : ∀ y x, y < A.side → A.g y = some x → x < A.side) (first : Fin n → Fin n) (y : Fin n) :
    weight (base i+side i) y.val (VisibleSweep.run A (VisibleOffset.localFirst i first)).out =
      (G.suffixContribution cut i (first y) y).card := by
  classical
  let rows := (VisibleSweep.run A (VisibleOffset.localFirst i first)).out
  let first' := VisibleOffset.localFirst i first
  let origin := base i+side i
  by_cases hy : y ∈ (cut i).right
  · obtain ⟨z,hz,he⟩ := Offset.right_coord ((padded_right_iff i y).mpr hy)
    have hzA : z < A.side := hSide.symm ▸ hz
    have hCard := VisibleOffset.liveKeys_card G hX i hSide hA hG first y hy
    have hSub : y.val - (base i+side i) = z := by omega
    rw [hSub] at hCard
    by_cases hQ : ∃ g, A.g z = some g ∧ first' z ≤ g ∧ g < A.side
    · have hMem : (z,(VisibleArrays.liveKeys A first' z).card) ∈ rows :=
        (VisibleReplay.run_mem_iff A first' _ _).mpr ⟨hzA,hQ,rfl⟩
      have hV := weight_of_member (origin := origin) (VisibleReplay.run_positions A first') hMem
      exact (by simpa [origin,he] using hV : weight origin y.val rows = _).trans hCard
    · have hZero : (VisibleArrays.liveKeys A first' z).card = 0 := by
        simp [VisibleReplay.absent_query_zero_at (fun x => hG z x hzA) hQ]
      have hWeight : weight origin y.val rows = 0 := by
        apply weight_zero_of_absent
        intro p hp hPos
        have e : p.1 = z := Nat.add_left_cancel (hPos.trans he)
        have hQual := (VisibleReplay.run_mem_iff A first' p.1 p.2).mp (by simpa using hp)
        exact hQ (e ▸ hQual.2.1)
      exact hWeight.trans (hZero.symm.trans hCard)
  · have hWeight : weight origin y.val rows = 0 := by
      apply weight_zero_of_absent
      intro p hp he
      have hLocal := (VisibleReplay.run_mem_iff A first' p.1 p.2).mp (by simpa using hp)
      have hP : y.val ∈ (Offset.cut (base i) (side i)).right := by
        rw [← he]
        exact Offset.right_mem.mpr (hSide ▸ hLocal.1)
      exact hy ((padded_right_iff i y).mp hP)
    exact hWeight.trans (by simp [suffixContribution,hy])

open OrderedGraph in
theorem run_verified {n H : ℕ} (G : OrderedGraph (Fin n)) (hX : G.Capped) (hPad : n ≤ 2 ^ H)
    (tables : CutIndex H → Arrays) (hSide : ∀ i, (tables i).side = side i)
    (hModel : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (hBounds : ∀ i y x, y < (tables i).side → (tables i).g y = some x → x < (tables i).side)
    (first : Fin n → Fin n) (y : Fin n) :
    (run tables first).out.getD y.val 0 = (G.visiblePredecessors (first y) y).card := by
  rw [run_get, ← DyadicCuts.total_suffix_count hPad G hX (first y) y]
  apply Finset.sum_congr rfl
  intro i _
  exact cut_weight G hX i (hSide i) (hModel i) (hBounds i) first y

theorem gather_steps {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (cuts : List (CutIndex H)) (acc : Array ℕ) :
    (gather tables first cuts acc).steps ≤ 4 +
      (cuts.map fun i => (VisibleSweep.run (tables i) (VisibleOffset.localFirst i first)).steps +
        12*(tables i).side+12).sum := by
  induction cuts generalizing acc with
  | nil => rfl
  | cons i is ih =>
    let ans := VisibleSweep.run (tables i) (VisibleOffset.localFirst i first)
    let next := addRows (base i+side i) ans.out acc
    have hAdd := addRows_steps (base i+side i) ans.out acc
    have hLen := VisibleReplay.run_length_le (tables i) (VisibleOffset.localFirst i first)
    have hRest := ih next.out
    change ans.steps + next.steps + (gather tables first is next.out).steps + 8 ≤
      4 + (ans.steps + 12*(tables i).side+12 +
        (is.map fun i => (VisibleSweep.run (tables i) (VisibleOffset.localFirst i first)).steps +
          12*(tables i).side+12).sum)
    change next.steps = 12*ans.out.length+4 at hAdd
    change ans.out.length ≤ (tables i).side at hLen
    omega

theorem run_steps {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n) :
    (run tables first).steps ≤ 4*n+8 +
      ∑ i, ((VisibleSweep.run (tables i) (VisibleOffset.localFirst i first)).steps+12*(tables i).side+12) := by
  have h := gather_steps tables first (cutList H) (Array.replicate n 0)
  rw [← List.sum_toFinset _ (cutList_nodup H)] at h
  have hAll : (cutList H).toFinset = Finset.univ := by
    ext i
    simp [cutList_mem]
  rw [hAll] at h
  change (gather tables first (cutList H) (Array.replicate n 0)).steps + 4*n+4 ≤ _
  omega

end ConvexLean.CutSchedule.VisibleHierarchy
