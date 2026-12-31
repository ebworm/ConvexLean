import ConvexLean.StartIteration

/-! Materialize the nonempty block groups, solve each one, then remove
    duplicate marks. All list traversals outside the hitting selector are
    part of the counted pass. -/
noncomputable section
namespace ConvexLean.StartWindows

open Cost (Counted)
open Directions (Grouped groupByKey)
open Prod.Lex

variable {n : Nat}

private def groupRuns {A K : Type} [LinearOrder K] (key : A → K) (cmp : Nat) :
    List A → Counted (List (List A))
  | [] => ⟨[], 4⟩
  | a :: rest =>
    let r := groupRuns key cmp rest
    ⟨Directions.pushGroup key a r.out, r.steps + cmp + 24⟩

private theorem groupRuns_out {A K : Type} [LinearOrder K] (key : A → K) (cmp : Nat) (xs : List A) :
    (groupRuns key cmp xs).out = groupByKey key xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [groupRuns, groupByKey, ih]

private theorem groupRuns_steps {A K : Type} [LinearOrder K] (key : A → K) (cmp : Nat) (xs : List A) :
    (groupRuns key cmp xs).steps ≤ (cmp + 24) * xs.length + 4 := by
  induction xs with
  | nil => simp [groupRuns]
  | cons a as ih => simp only [groupRuns, List.length_cons, Nat.mul_succ]; omega

def sortedGroups {A K : Type} [LinearOrder K] (key : A → K) (cmp : Nat)
    (xs : List A) : Counted (List (List A)) :=
  let s := Cost.sort (fun a b => decide (key a ≤ key b)) cmp xs
  let r := groupRuns key cmp s.out
  ⟨r.out, s.steps + r.steps + 8⟩

theorem sortedGroups_spec {A K : Type} [LinearOrder K] (key : A → K) (cmp : Nat) (xs : List A) :
    let gs := (sortedGroups key cmp xs).out
    gs.flatten.Perm xs ∧ Grouped key gs := by
  let le := fun a b : A => decide (key a ≤ key b)
  let s := Cost.sort le cmp xs
  have hOrder : s.out.Pairwise (fun a b => key a ≤ key b) := by
    apply (Cost.sort_pairwise le cmp xs _ _).imp
    · intro a b h
      exact of_decide_eq_true h
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    · intro a b
      rw [Bool.or_eq_true]
      exact (le_total (key a) (key b)).imp decide_eq_true decide_eq_true
  change (groupRuns key cmp s.out).out.flatten.Perm xs ∧ Grouped key (groupRuns key cmp s.out).out
  rw [groupRuns_out, Directions.flatten_groupByKey]
  exact ⟨Cost.sort_perm le cmp xs, Directions.groupByKey_grouped key s.out hOrder⟩

theorem sortedGroups_steps {A K : Type} [LinearOrder K] (key : A → K) (cmp : Nat) (xs : List A) :
    (sortedGroups key cmp xs).steps ≤
      ((cmp + 96) * (xs.length.log2 + 2)) * max 1 xs.length + (cmp + 24) * xs.length + 12 := by
  let s := Cost.sort (fun a b : A => decide (key a ≤ key b)) cmp xs
  have hLen : s.out.length = xs.length := (Cost.sort_perm _ _ _).length_eq
  have hSort := Cost.sort_steps_log (fun a b : A => decide (key a ≤ key b)) cmp xs
  have hGroup := groupRuns_steps key cmp s.out
  rw [hLen] at hGroup
  change s.steps + (groupRuns key cmp s.out).steps + 8 ≤ _
  have hBoth := Nat.add_le_add_right (Nat.add_le_add hSort hGroup) 8
  exact hBoth.trans (by omega)

def block (width : Nat) (mark : Mark n) : Nat := mark.point.val / width

def blockGroups (width : Nat) (marks : List (Mark n)) : Counted (List (List (Mark n))) :=
  sortedGroups (block width) 24 marks

theorem blockGroups_spec (width : Nat) (marks : List (Mark n)) :
    let gs := (blockGroups width marks).out
    gs.flatten.Perm marks ∧ Grouped (block width) gs := sortedGroups_spec _ _ _

theorem blockGroups_steps (width : Nat) (marks : List (Mark n)) :
    (blockGroups width marks).steps ≤
      (120 * (marks.length.log2 + 2)) * max 1 marks.length + 48 * marks.length + 12 :=
  sortedGroups_steps (block width) 24 marks

theorem groupCount_le {A : Type} (groups : List (List A)) (h : [] ∉ groups) :
    groups.length ≤ groups.flatten.length := by
  induction groups with
  | nil => simp
  | cons g gs ih =>
    have hg : g ≠ [] := fun he => h (by simp [he])
    have ht : [] ∉ gs := fun he => h (List.mem_cons_of_mem _ he)
    have hi := ih ht
    have hn := List.length_pos_iff.mpr hg
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

private def markKey (mark : Mark n) : Fin n ×ₗ ℝ := toLex (mark.point, mark.slope)

private theorem markKey_injective : Function.Injective (@markKey n) := by
  intro a b h
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  have h' : (a, x) = (b, y) := toLex_inj.mp h
  cases h'
  rfl

private def takeHeads : List (List (Mark n)) → Counted (List (Mark n))
  | [] => ⟨[], 4⟩
  | [] :: gs =>
    let rest := takeHeads gs
    ⟨rest.out, rest.steps + 12⟩
  | (x :: _) :: gs =>
    let rest := takeHeads gs
    ⟨x :: rest.out, rest.steps + 12⟩

private theorem takeHeads_out (xs : List (List (Mark n))) : (takeHeads xs).out = xs.filterMap List.head? := by
  induction xs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [takeHeads, ih, List.filterMap_cons, List.head?]

private theorem takeHeads_steps (xs : List (List (Mark n))) : (takeHeads xs).steps ≤ 12 * xs.length + 4 := by
  induction xs with
  | nil => simp [takeHeads]
  | cons g gs ih => cases g <;> simp only [takeHeads, List.length_cons, Nat.mul_succ] <;> omega

private theorem takeHeads_length {groups : List (List (Mark n))} (h : [] ∉ groups) :
    (takeHeads groups).out.length = groups.length := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    have ht : [] ∉ gs := fun he => h (List.mem_cons_of_mem _ he)
    cases g with
    | nil => exact (h List.mem_cons_self).elim
    | cons a as => simp [takeHeads, ih ht]

private theorem takeHeads_length_le (groups : List (List (Mark n))) :
    (takeHeads groups).out.length ≤ groups.length := by
  induction groups with
  | nil => simp [takeHeads]
  | cons g gs ih => cases g <;> simp only [takeHeads, List.length_cons] <;> omega

private theorem head_mem {g : List (Mark n)} {m : Mark n} (h : g.head? = some m) : m ∈ g := by
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp h
  exact List.mem_cons_self

private theorem takeHeads_order {groups : List (List (Mark n))} {R : Mark n → Mark n → Prop}
    (h : groups.Pairwise (fun b c => ∀ a ∈ b, ∀ d ∈ c, R a d)) : (takeHeads groups).out.Pairwise R := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons front groups hBefore hGroups ih =>
    cases front with
    | nil => exact ih
    | cons a as =>
      refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro b hb
      have hm : b ∈ groups.filterMap List.head? := by rwa [takeHeads_out] at hb
      obtain ⟨g, hg, hB⟩ := List.mem_filterMap.mp hm
      exact hBefore g hg a (by simp) b (head_mem hB)

theorem blockGroups_length (width : Nat) (marks : List (Mark n)) :
    (blockGroups width marks).out.length ≤ n / width + 1 := by
  let gs := (blockGroups width marks).out
  obtain ⟨_, hg⟩ := blockGroups_spec width marks
  let keys := (takeHeads gs).out.map (block width)
  have hLen : keys.length = gs.length := by rw [List.length_map, takeHeads_length hg.nonempty]
  have hOrder : keys.Pairwise (· < ·) := List.pairwise_map.mpr (takeHeads_order hg.ordered)
  have hNodup : keys.Nodup := hOrder.imp Nat.ne_of_lt
  have hSubset : keys.toFinset ⊆ Finset.range (n / width + 1) := by
    intro k hk
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right m.point.isLt.le))
  have h := Finset.card_le_card hSubset
  rw [List.toFinset_card_of_nodup hNodup, hLen, Finset.card_range] at h
  exact h

def uniqueMarks (marks : List (Mark n)) : Counted (List (Mark n)) :=
  let gs := sortedGroups markKey 24 marks
  let rs := takeHeads gs.out
  ⟨rs.out, gs.steps + rs.steps + 8⟩

theorem uniqueMarks_mem (marks : List (Mark n)) (m : Mark n) :
    m ∈ (uniqueMarks marks).out ↔ m ∈ marks := by
  let gs := (sortedGroups markKey 24 marks).out
  obtain ⟨hPerm, hGroup⟩ := sortedGroups_spec markKey 24 marks
  change m ∈ (takeHeads gs).out ↔ m ∈ marks
  rw [takeHeads_out, ← hPerm.mem_iff]
  constructor
  · intro hm
    obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp hm
    exact List.mem_flatten.mpr ⟨g, hg, head_mem he⟩
  · intro hm
    obtain ⟨g, hg, hIn⟩ := List.mem_flatten.mp hm
    cases g with
    | nil => simp at hIn
    | cons head tail =>
      have hEq : head = m := markKey_injective (hGroup.homogeneous _ hg _ (by simp) _ hIn)
      exact List.mem_filterMap.mpr ⟨head :: tail, hg, by simp [hEq]⟩

theorem uniqueMarks_length (marks : List (Mark n)) : (uniqueMarks marks).out.length ≤ marks.length := by
  let gs := (sortedGroups markKey 24 marks).out
  obtain ⟨hp, hg⟩ := sortedGroups_spec markKey 24 marks
  have h := (groupCount_le gs hg.nonempty).trans hp.length_eq.le
  change (takeHeads gs).out.length ≤ _
  exact (takeHeads_length_le gs).trans h

theorem uniqueMarks_nodup (marks : List (Mark n)) : (uniqueMarks marks).out.Nodup := by
  obtain ⟨_, hGroup⟩ := sortedGroups_spec markKey 24 marks
  exact (takeHeads_order hGroup.ordered).imp (fun h he => h.ne (congrArg markKey he))

theorem uniqueMarks_steps (marks : List (Mark n)) :
    (uniqueMarks marks).steps ≤
      (120 * (marks.length.log2 + 2)) * max 1 marks.length + 60 * marks.length + 24 := by
  let gs := sortedGroups markKey 24 marks
  obtain ⟨hp, hg⟩ := sortedGroups_spec markKey 24 marks
  have hCount := (groupCount_le gs.out hg.nonempty).trans hp.length_eq.le
  have hHeads := (takeHeads_steps gs.out).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hCount) 4)
  have hSort := sortedGroups_steps markKey 24 marks
  change gs.steps + (takeHeads gs.out).steps + 8 ≤ _
  have hBoth := Nat.add_le_add_right (Nat.add_le_add hSort hHeads) 8
  convert hBoth using 1
  ring

private def appendMarks (tail : List (Mark n)) : List (Mark n) → Counted (List (Mark n))
  | [] => ⟨tail, 4⟩
  | m :: ms =>
    let rest := appendMarks tail ms
    ⟨m :: rest.out, rest.steps + 12⟩

private theorem appendMarks_out (tail front : List (Mark n)) : (appendMarks tail front).out = front ++ tail := by
  induction front with
  | nil => rfl
  | cons m ms ih => simp [appendMarks, ih]

private theorem appendMarks_steps (tail front : List (Mark n)) : (appendMarks tail front).steps = 12 * front.length + 4 := by
  induction front with
  | nil => rfl
  | cons m ms ih => simp only [appendMarks, ih, List.length_cons, Nat.mul_succ]

abbrev WindowSelector (n : Nat) := Nat → Nat → List (RoundChoice n) → Counted (List (Mark n))

def runGroups (P : Input n) (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width) :
    List (List (Mark n)) → Counted (List (Mark n))
  | [] => ⟨[], 4⟩
  | group :: groups =>
    let pool := roundPool P width t hWidth group
    let picked := select width t pool.out
    let rest := runGroups P select width t hWidth groups
    let merged := appendMarks rest.out picked.out
    ⟨merged.out, pool.steps + picked.steps + rest.steps + merged.steps + 12⟩

theorem runGroups_mem (P : Input n) (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width)
    (groups : List (List (Mark n))) (m : Mark n) : m ∈ (runGroups P select width t hWidth groups).out ↔
      ∃ g ∈ groups, m ∈ (select width t (roundPool P width t hWidth g).out).out := by
  induction groups with
  | nil => simp [runGroups]
  | cons g gs ih =>
    rw [runGroups, appendMarks_out, List.mem_append, ih]
    constructor
    · rintro (hg | ⟨q, hq, hm⟩)
      · exact ⟨g, List.mem_cons_self, hg⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, hm⟩
    · rintro ⟨q, hq, hm⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl hm
      · exact Or.inr ⟨q, hq, hm⟩

theorem runGroups_exact_steps (P : Input n) (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width)
    (groups : List (List (Mark n))) :
    (runGroups P select width t hWidth groups).steps = (groups.map fun g =>
      let r := roundPool P width t hWidth g
      let q := select width t r.out
      r.steps + q.steps + 12 * q.out.length + 16).sum + 4 := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp only [runGroups, appendMarks_steps, ih, List.map_cons, List.sum_cons]; omega

theorem runGroups_steps {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width) (groups : List (List (Mark n)))
    (perMark perWindow : Nat)
    (hSelect : ∀ g ∈ groups, let pool := (roundPool P width t hWidth g).out
      (select width t pool).steps + 12 * (select width t pool).out.length ≤ perMark * g.length + perWindow) :
    (runGroups P select width t hWidth groups).steps ≤
      (roundMarkBudget width t + perMark) * groups.flatten.length + (perWindow + 20) * groups.length + 4 := by
  induction groups with
  | nil => simp [runGroups]
  | cons g gs ih =>
    let r := roundPool P width t hWidth g
    let q := select width t r.out
    have hHead : r.steps ≤ roundMarkBudget width t * g.length + 4 := roundPool_steps hx width t hWidth g
    have hCost : q.steps + 12 * q.out.length ≤ perMark * g.length + perWindow := hSelect g (by simp)
    have hTail := ih (fun x hx => hSelect x (List.mem_cons_of_mem _ hx))
    rw [List.flatten_cons, List.length_append, List.length_cons]
    simp only [runGroups, appendMarks_steps]
    change r.steps + q.steps + (runGroups P select width t hWidth gs).steps + (12 * q.out.length + 4) + 12 ≤ _
    calc
      _ = r.steps + (q.steps + 12 * q.out.length) + (runGroups P select width t hWidth gs).steps + 16 := by ring
      _ ≤ (roundMarkBudget width t * g.length + 4) + (perMark * g.length + perWindow) +
          ((roundMarkBudget width t + perMark) * gs.flatten.length + (perWindow + 20) * gs.length + 4) + 16 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hHead hCost) hTail) _
      _ = _ := by ring

theorem runGroups_length (P : Input n) (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width)
    (groups : List (List (Mark n))) (cap : Nat)
    (hCap : ∀ g ∈ groups, (select width t (roundPool P width t hWidth g).out).out.length ≤ cap) :
    (runGroups P select width t hWidth groups).out.length ≤ cap * groups.length := by
  induction groups with
  | nil => simp [runGroups]
  | cons g gs ih =>
    have hHead := hCap g (by simp)
    have hTail := ih (fun x hx => hCap x (List.mem_cons_of_mem _ hx))
    simp only [runGroups, appendMarks_out, List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem runGroups_length_by_mark (P : Input n) (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width)
    (groups : List (List (Mark n))) (perMark : Nat)
    (hCap : ∀ g ∈ groups,
      (select width t (roundPool P width t hWidth g).out).out.length ≤ perMark * g.length) :
    (runGroups P select width t hWidth groups).out.length ≤ perMark * groups.flatten.length := by
  induction groups with
  | nil => simp [runGroups]
  | cons g gs ih =>
    have hHead := hCap g (by simp)
    have hTail := ih (fun x hx => hCap x (List.mem_cons_of_mem _ hx))
    simp only [runGroups, appendMarks_out, List.length_append, List.flatten_cons, Nat.mul_add]
    omega

def startPass (P : Input n) (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width)
    (marks : List (Mark n)) : Counted (List (Mark n)) :=
  let groups := blockGroups width marks
  let next := runGroups P select width t hWidth groups.out
  let unique := uniqueMarks next.out
  ⟨unique.out, groups.steps + next.steps + unique.steps + 8⟩

theorem startPass_nodup (P : Input n) (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width)
    (marks : List (Mark n)) : (startPass P select width t hWidth marks).out.Nodup := uniqueMarks_nodup _

theorem startPass_length (P : Input n) (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width)
    (marks : List (Mark n)) (cap : Nat)
    (hCap : ∀ g ∈ (blockGroups width marks).out,
      (select width t (roundPool P width t hWidth g).out).out.length ≤ cap) :
    (startPass P select width t hWidth marks).out.length ≤ cap * (n / width + 1) := by
  let gs := (blockGroups width marks).out
  let pass := runGroups P select width t hWidth gs
  exact ((uniqueMarks_length pass.out).trans (runGroups_length P select width t hWidth gs cap hCap)).trans
    (Nat.mul_le_mul_left cap (blockGroups_length width marks))

def sortBudget (m : Nat) : Nat := (120 * (m.log2 + 2)) * max 1 m + 60 * m + 24

private theorem sortBudget_mono : Monotone sortBudget := by
  intro u v huv
  have hLog : u.log2 ≤ v.log2 := by
    cases u with
    | zero => simp
    | succ u =>
      exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (Nat.succ_ne_zero u)).trans huv)
  unfold sortBudget
  gcongr

theorem startPass_steps {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (select : WindowSelector n) (width t : Nat) (hWidth : 0 < width) (marks : List (Mark n))
    (perMark perWindow cap : Nat)
    (hSelect : ∀ g ∈ (blockGroups width marks).out, let pool := (roundPool P width t hWidth g).out
      (select width t pool).steps + 12 * (select width t pool).out.length ≤ perMark * g.length + perWindow)
    (hCap : ∀ g ∈ (blockGroups width marks).out,
      (select width t (roundPool P width t hWidth g).out).out.length ≤ cap) :
    (startPass P select width t hWidth marks).steps ≤ sortBudget marks.length +
      (roundMarkBudget width t + perMark) * marks.length + (perWindow + 20) * (n / width + 1) +
      sortBudget (cap * (n / width + 1)) + 12 := by
  let groups := blockGroups width marks
  let pass := runGroups P select width t hWidth groups.out
  let dedup := uniqueMarks pass.out
  have hBlocks := blockGroups_steps width marks
  have hGroups := blockGroups_length width marks
  have hFlat := (blockGroups_spec width marks).1.length_eq
  have hRun := runGroups_steps hx select width t hWidth groups.out perMark perWindow hSelect
  have hLen := (runGroups_length P select width t hWidth groups.out cap hCap).trans (Nat.mul_le_mul_left cap hGroups)
  have hUnique := (uniqueMarks_steps pass.out).trans (sortBudget_mono hLen)
  change groups.steps ≤ _ at hBlocks
  have hb : groups.steps ≤ sortBudget marks.length := hBlocks.trans (by unfold sortBudget; omega)
  change groups.out.flatten.length = marks.length at hFlat
  rw [hFlat] at hRun
  have hr := hRun.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hGroups) _) 4)
  change dedup.steps ≤ sortBudget (cap * (n / width + 1)) at hUnique
  change groups.steps + pass.steps + dedup.steps + 8 ≤ _
  have hBoth := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hb hr) hUnique) 8
  convert hBoth using 1
  ring

def SelectorCovers (P : Input n) (select : WindowSelector n) : Prop :=
  ∀ (width t : Nat), 4 ≤ t → ∀ hWidth : 0 < width,
    ∀ group : List (Mark n), group.Pairwise (fun m m' => block width m = block width m') →
    let pool := (roundPool P width t hWidth group).out
    ∀ c ∈ pool, ∃ m ∈ (select width t pool).out, HitsInternal P m c.chosen.edges

theorem startPass_covers {P : Input n} {select : WindowSelector n} (covers : SelectorCovers P select)
    (width t : Nat) (hT : 4 ≤ t) (hWidth : 0 < width) (current : List (Mark n)) :
    ∀ m ∈ current, ∃ group, m ∈ group ∧
      ∀ c ∈ (roundPool P width t hWidth group).out,
        ∃ m ∈ (startPass P select width t hWidth current).out, HitsInternal P m c.chosen.edges := by
  obtain ⟨hp, hg⟩ := blockGroups_spec width current
  intro m hm
  obtain ⟨g, hgi, hgm⟩ := List.mem_flatten.mp (hp.mem_iff.mpr hm)
  refine ⟨g, hgm, ?_⟩
  intro c hc
  have hSame : g.Pairwise (fun x y => block width x = block width y) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj _ =>
      hg.homogeneous _ hgi _ (List.getElem_mem hi) _ (List.getElem_mem hj)
  obtain ⟨x, hx, hHit⟩ := covers width t hT hWidth g hSame c hc
  have hi := (runGroups_mem P select width t hWidth _ x).mpr ⟨g, hgi, hx⟩
  exact ⟨x, (uniqueMarks_mem _ _).mpr hi, hHit⟩

end ConvexLean.StartWindows

namespace ConvexLean.StartWindows

open Cost (Counted)

private def groupRunsWith {A : Type} (same : A → A → Bool) (fee : Nat) : List A → Counted (List (List A))
  | [] => ⟨[], 4⟩
  | a :: as =>
    let tail := groupRunsWith same fee as
    let out := match tail.out with
      | (b :: more) :: rest =>
        if same a b then (a :: b :: more) :: rest else [a] :: (b :: more) :: rest
      | rest => [a] :: rest
    ⟨out, tail.steps + fee + 24⟩

private theorem groupRunsWith_ref {A B K : Type} [LinearOrder K] (f : A → B) (key : B → K)
    (same : A → A → Bool) (hSame : ∀ a b, same a b = true ↔ key (f a) = key (f b))
    (fee cmp k : Nat) (hk : 1 ≤ k) (hCost : fee + 24 ≤ k * (cmp + 24)) (xs : List A) :
    (groupRunsWith same fee xs).out.map (List.map f) = (groupRuns key cmp (xs.map f)).out ∧
      (groupRunsWith same fee xs).steps ≤ k * (groupRuns key cmp (xs.map f)).steps := by
  induction xs with
  | nil => simp only [List.map_nil, groupRunsWith, groupRuns, true_and]; omega
  | cons a as ih =>
    obtain ⟨hOut, hSteps⟩ := ih
    constructor
    · simp only [groupRunsWith, List.map_cons, groupRuns, ← hOut]
      cases (groupRunsWith same fee as).out with
      | nil => rfl
      | cons es rest =>
        cases es with
        | nil => rfl
        | cons e more =>
          by_cases h : same a e = true
          · simp only [ite_eq_left h, List.map_cons, Directions.pushGroup, ite_eq_left ((hSame a e).mp h)]
          · simp only [ite_eq_right h, List.map_cons, List.map_nil, Directions.pushGroup, ite_eq_right (mt (hSame a e).mpr h)]
    · simp only [groupRunsWith, List.map_cons, groupRuns]
      rw [Nat.add_assoc, Nat.add_assoc, Nat.mul_add]
      exact Nat.add_le_add hSteps hCost

/-- Sort and group with supplied comparisons for the stored representation. -/
def sortedGroupsWith {A : Type} (le same : A → A → Bool) (leFee sameFee : Nat)
    (xs : List A) : Counted (List (List A)) :=
  let sorted := Cost.sort le leFee xs
  let grouped := groupRunsWith same sameFee sorted.out
  ⟨grouped.out, sorted.steps + grouped.steps + 8⟩

theorem sortedGroupsWith_ref {A B K : Type} [LinearOrder K] (f : A → B) (key : B → K)
    (le same : A → A → Bool)
    (hLe : ∀ a b, le a b = decide (key (f a) ≤ key (f b)))
    (hSame : ∀ a b, same a b = true ↔ key (f a) = key (f b))
    (leFee sameFee cmp k : Nat) (hk : 1 ≤ k) (hLeFee : leFee + 16 ≤ k * (cmp + 16))
    (hSameFee : sameFee + 24 ≤ k * (cmp + 24)) (xs : List A) :
    (sortedGroupsWith le same leFee sameFee xs).out.map (List.map f) = (sortedGroups key cmp (xs.map f)).out ∧
      (sortedGroupsWith le same leFee sameFee xs).steps ≤ k * (sortedGroups key cmp (xs.map f)).steps := by
  let sorted := Cost.sort le leFee xs
  let ref := Cost.sort (fun a b => decide (key a ≤ key b)) cmp (xs.map f)
  have h := Cost.sort_map_ref f le (fun a b => decide (key a ≤ key b)) hLe leFee cmp k hk hLeFee xs
  have hs : sorted.out.map f = ref.out := h.1
  have hFee : sorted.steps ≤ k * ref.steps := h.2
  obtain ⟨hOut, hCost⟩ := groupRunsWith_ref f key same hSame sameFee cmp k hk hSameFee sorted.out
  rw [hs] at hOut hCost
  change (groupRunsWith same sameFee sorted.out).out.map (List.map f) = (groupRuns key cmp ref.out).out ∧
    sorted.steps + (groupRunsWith same sameFee sorted.out).steps + 8 ≤
      k * (ref.steps + (groupRuns key cmp ref.out).steps + 8)
  simp only [hOut, true_and, Nat.mul_add]
  omega

end ConvexLean.StartWindows

namespace ConvexLean.StartWindows

open Cost (Counted)
open Prod.Lex

variable {n : ℕ}

theorem uniqueMarks_shape (marks : List (Mark n)) :
    let groups := sortedGroups (fun m : Mark n => toLex (m.point,m.slope)) 24 marks
    (uniqueMarks marks).out = groups.out.filterMap List.head? ∧
      (uniqueMarks marks).steps = groups.steps + 12 * groups.out.length + 12 := by
  have hHead (gs : List (List (Mark n))) : (takeHeads gs).steps = 12 * gs.length + 4 := by
    induction gs with
    | nil => rfl
    | cons g gs ih => cases g <;> simp only [takeHeads, ih, List.length_cons, Nat.mul_succ]
  constructor
  · exact takeHeads_out _
  · change (sortedGroups markKey 24 marks).steps + (takeHeads (sortedGroups markKey 24 marks).out).steps + 8 =
      (sortedGroups markKey 24 marks).steps + 12 * (sortedGroups markKey 24 marks).out.length + 12
    rw [hHead]
    omega

theorem runGroups_cons_eq (P : Input n) (select : WindowSelector n) (width t : ℕ) (hWidth : 0 < width)
    (g : List (Mark n)) (gs : List (List (Mark n))) :
    let pool := roundPool P width t hWidth g
    let picked := select width t pool.out
    let rest := runGroups P select width t hWidth gs
    runGroups P select width t hWidth (g :: gs) =
      ⟨picked.out ++ rest.out, pool.steps + picked.steps + rest.steps + 12 * picked.out.length + 16⟩ := by
  simp only [runGroups, appendMarks_out, appendMarks_steps]
  rfl

end ConvexLean.StartWindows
