import ConvexLean.BalancedStatus

/-! Ordered status insertion and deletion of one maximal tied-height block.
    The event code locates both ends by AVL rank searches and never scans
    the full active set to find that block. -/
noncomputable section
namespace ConvexLean.StatusEvents

open BalancedStatus (Balanced size rank insertAt eraseAt atRank)
open ChainReplacement (Entry Layer get lineAt)
open MeetingTree (Tree Before After Meeting)
open Cost (Counted)

variable {n : Nat}

private def comesBefore (P : Input n) (time : ℝ) (u v : Fin n) : Bool :=
  decide (lineAt P u time < lineAt P v time ∨
    lineAt P u time = lineAt P v time ∧ (P.pt v).1 < (P.pt u).1)

private theorem comesBefore_iff {P : Input n} {time : ℝ} {u v : Fin n} :
    comesBefore P time u v = true ↔ After P time u v := by
  simp only [comesBefore, decide_eq_true_eq, After]
  constructor
  · rintro (hlt | ⟨he, hx⟩)
    · exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
    · exact ⟨he.le, fun _ => hx⟩
  · rintro ⟨hle, hTie⟩
    exact (lt_or_eq_of_le hle).imp_right fun he => ⟨he, hTie he⟩

private theorem after_trans {P : Input n} {time : ℝ} {a b c : Fin n}
    (h₁ : After P time a b) (h₂ : After P time b c) : After P time a c := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  intro he
  have hab := h₁.1.antisymm (by rw [he]; exact h₂.1)
  have hbc := h₂.1.antisymm (by rw [← he]; exact h₁.1)
  exact (h₂.2 hbc).trans (h₁.2 hab)

private theorem after_total {P : Input n} {time : ℝ} {u v : Fin n}
    (hx : Function.Injective fun i => (P.pt i).1) (hne : u ≠ v) : After P time u v ∨ After P time v u := by
  rcases lt_trichotomy (lineAt P u time) (lineAt P v time) with h | h | h
  · exact Or.inl ⟨h.le, fun he => (h.ne he).elim⟩
  · rcases lt_or_gt_of_ne (fun he => hne (hx he)) with hup | hvp
    · exact Or.inr ⟨h.ge, fun _ => hup⟩
    · exact Or.inl ⟨h.le, fun _ => hvp⟩
  · exact Or.inr ⟨h.le, fun he => (h.ne he).elim⟩

theorem ordered_insert_at_count {α : Type} {xs : List α} {r : α → α → Prop} {u : α}
    (test : α → Bool) (h : xs.Pairwise r)
    (isPrefix : xs.Pairwise fun a b => test b = true → test a = true)
    (hLeft : ∀ v ∈ xs, test v = true → r v u)
    (hRight : ∀ v ∈ xs, ¬ test v = true → r u v) :
    (xs.insertIdx (xs.countP test) u).Pairwise r := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    obtain ⟨hThis, hTail⟩ := List.pairwise_cons.mp h
    obtain ⟨hTrue, hPrefix⟩ := List.pairwise_cons.mp isPrefix
    by_cases hv : test v = true
    · have hI := ih hTail hPrefix
        (fun x hx => hLeft x (List.mem_cons_of_mem _ hx))
        (fun x hx => hRight x (List.mem_cons_of_mem _ hx))
      simp only [List.countP_cons, hv, ite_true, List.insertIdx_succ_cons]
      refine List.pairwise_cons.mpr ⟨?_, hI⟩
      intro x hx
      rcases List.mem_cons.mp (List.insertIdx_subset_cons _ _ _ hx) with rfl | hm
      · exact hLeft v (by simp) hv
      · exact hThis x hm
    · have hTailFalse : ∀ x ∈ xs, ¬ test x = true := fun x hx ht => hv (hTrue x hx ht)
      have hCount := List.countP_eq_zero.mpr hTailFalse
      simp only [List.countP_cons, ite_eq_right hv, hCount]
      exact List.pairwise_cons.mpr ⟨fun x hx => hRight x hx (by
        rcases List.mem_cons.mp hx with rfl | hm
        · exact hv
        · exact hTailFalse x hm), h⟩

/-- Insert an activation using the status order immediately after its time. -/
def insertActive (P : Input n) (time : ℝ) (u : Fin n) (t : Tree n) : Counted (Tree n) :=
  let index := rank (fun v => comesBefore P time v u) 40 t
  let edit := insertAt P u t index.out
  ⟨edit.out, index.steps + edit.steps + 12⟩

theorem insertActive_spec {P : Input n} {time : ℝ} {u : Fin n} {t : Tree n}
    (hx : Function.Injective fun i => (P.pt i).1) (h : Balanced P t)
    (ord : t.lines.Pairwise (After P time)) (fresh : u ∉ t.lines) :
    let out := (insertActive P time u t).out
    Balanced P out ∧ out.lines.Pairwise (After P time) ∧
      out.lines.length = t.lines.length + 1 ∧ (∀ v, v ∈ out.lines ↔ v = u ∨ v ∈ t.lines) := by
  let test := fun v => comesBefore P time v u
  have hPrefix : t.lines.Pairwise fun a b => test b = true → test a = true :=
    ord.imp fun h₁ h₂ => comesBefore_iff.mpr (after_trans h₁ (comesBefore_iff.mp h₂))
  have hr := BalancedStatus.rank_spec h test 40 hPrefix
  have hi : t.lines.countP test ≤ size t := by simpa [h.size_eq] using List.countP_le_length (l := t.lines) (p := test)
  have hIndex : (rank test 40 t).out ≤ size t := hr ▸ hi
  obtain ⟨hout, hlines, _, _⟩ := BalancedStatus.insertAt_spec (u := u) h _ hIndex
  change Balanced P (insertAt P u t (rank test 40 t).out).out ∧ _ ∧ _ ∧ _
  refine ⟨hout, ?_, ?_, ?_⟩
  · change ((insertAt P u t (rank test 40 t).out).out.lines).Pairwise (After P time)
    rw [hlines, hr]
    refine ordered_insert_at_count test ord hPrefix (fun _ _ => comesBefore_iff.mp) ?_
    intro v hv ht
    have hne : u ≠ v := fun he => fresh (he.symm ▸ hv)
    exact (after_total (time := time) hx hne).resolve_right (fun hh => ht (comesBefore_iff.mpr hh))
  · change (insertAt P u t (rank test 40 t).out).out.lines.length = _
    rw [hlines, hr, List.length_insertIdx_of_le_length (h.size_eq ▸ hi)]
  · intro v
    change v ∈ (insertAt P u t (rank test 40 t).out).out.lines ↔ _
    rw [hlines, hr, List.mem_insertIdx (h.size_eq ▸ hi)]

theorem insertActive_steps {P : Input n} {time : ℝ} {u : Fin n} {t : Tree n} (h : Balanced P t) :
    (insertActive P time u t).steps ≤ 656 * (size t).log2 + 412 := by
  let test := fun v => comesBefore P time v u
  have hRank := BalancedStatus.rank_steps_log h test 40
  have hInsert := BalancedStatus.insertAt_steps_log (u := u) h (rank test 40 t).out
  change (rank test 40 t).steps + (insertAt P u t (rank test 40 t).out).steps + 12 ≤ _
  simp only [show 40 + 32 = 72 by decide, Nat.mul_add, Nat.mul_assoc] at hRank
  omega

private def lessHeight (P : Input n) (time y : ℝ) (u : Fin n) : Bool :=
  decide (lineAt P u time < y)

private def leHeight (P : Input n) (time y : ℝ) (u : Fin n) : Bool :=
  decide (lineAt P u time ≤ y)

private theorem height_partition (P : Input n) (time y : ℝ) (xs : List (Fin n))
    (hOrder : xs.Pairwise fun u v => lineAt P u time ≤ lineAt P v time) :
    ∃ pre block post, xs = pre ++ block ++ post ∧
      pre.length = xs.countP (lessHeight P time y) ∧
      pre.length + block.length = xs.countP (leHeight P time y) ∧
      (∀ u ∈ pre, lineAt P u time < y) ∧ (∀ u ∈ block, lineAt P u time = y) ∧
      (∀ u ∈ post, y < lineAt P u time) := by
  induction xs with
  | nil => exact ⟨[], [], [], rfl, rfl, rfl, by simp, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hOrder
    obtain ⟨pre, block, post, hxs, hlo, hhi, hPre, hBlock, hPost⟩ := ih hTail
    rcases lt_trichotomy (lineAt P a time) y with hlt | heq | hgt
    · refine ⟨a :: pre, block, post, by simp [hxs], ?_, ?_, ?_, hBlock, hPost⟩
      · simp [lessHeight, hlt, List.countP_cons, ← hlo, Nat.add_comm]
      · simp [leHeight, hlt.le, List.countP_cons, ← hhi, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hlt
        · exact hPre u hu
    · have hEmpty : pre = [] := by
        cases pre with
        | nil => rfl
        | cons b bs =>
          have hb : b ∈ xs := by rw [hxs]; simp
          exact ((hPre b (by simp)).not_ge (heq ▸ hHead b hb)).elim
      subst pre
      refine ⟨[], a :: block, post, by simp [hxs], ?_, ?_, by simp, ?_, hPost⟩
      · simpa [lessHeight, heq, List.countP_cons] using hlo
      · simp [leHeight, heq, List.countP_cons, ← hhi]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact heq
        · exact hBlock u hu
    · have hAll : ∀ u ∈ a :: xs, y < lineAt P u time := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hgt
        · exact hgt.trans_le (hHead u hu)
      have hLess : (a :: xs).countP (lessHeight P time y) = 0 :=
        List.countP_eq_zero.mpr fun u hu => by simpa [lessHeight] using (hAll u hu).not_gt
      have hLe : (a :: xs).countP (leHeight P time y) = 0 :=
        List.countP_eq_zero.mpr fun u hu => by simpa [leHeight] using (hAll u hu).not_ge
      exact ⟨[], [], a :: xs, rfl, hLess.symm, hLe.symm, by simp, by simp, hAll⟩

structure Status (n : Nat) where
  active : Tree n
  answers : Layer n

private def writeAnswer (s : Layer n) (q : Fin n) (answer : Entry n) : Layer n :=
  s.set q.val (some answer) q.isLt

private theorem get_writeAnswer (s : Layer n) (q v : Fin n) (answer : Entry n) :
    get (writeAnswer s q answer) v = if v = q then some answer else get s v := by
  by_cases he : v = q
  · subst v
    simp [writeAnswer, ChainReplacement.get]
  · have hne : q.val ≠ v.val := fun h => he (Fin.ext h.symm)
    simp [writeAnswer, ChainReplacement.get, he, Vector.getElem_set_ne _ _ hne]

/-- Keep the first line at a common height and remove the remaining lines
    in that block. The fixed rank points at the next line after each erasure. -/
def prune (P : Input n) (answer : Entry n) (index : Nat) : Nat → Status n → Counted (Status n)
  | 0, s => ⟨s, 8⟩
  | count + 1, s =>
    let next := atRank s.active index
    match next.out with
    | none => ⟨s, next.steps + 8⟩
    | some u =>
      let edit := eraseAt P s.active index
      let rest := prune P answer index count ⟨edit.out, writeAnswer s.answers u answer⟩
      ⟨rest.out, next.steps + edit.steps + rest.steps + 24⟩

private theorem prune_spec (P : Input n) (answer : Entry n) (s : Status n)
    (pre removed post : List (Fin n)) (h : Balanced P s.active)
    (hLines : s.active.lines = pre ++ removed ++ post) :
    let result := prune P answer pre.length removed.length s
    Balanced P result.out.active ∧ result.out.active.lines = pre ++ post ∧
      ∀ v, get result.out.answers v = if v ∈ removed then some answer else get s.answers v := by
  induction removed generalizing s with
  | nil => simpa [prune] using (show Balanced P s.active ∧ s.active.lines = pre ++ post from
      ⟨h, by simpa using hLines⟩)
  | cons u removed ih =>
    have he : s.active.lines = pre ++ u :: (removed ++ post) := by simpa [List.append_assoc] using hLines
    have hIndex : pre.length < size s.active := by rw [h.size_eq, he]; simp
    have hRead : (atRank s.active pre.length).out = some u := by
      rw [BalancedStatus.atRank_spec h, he, List.getElem?_append_right le_rfl]
      simp
    let edit := eraseAt P s.active pre.length
    obtain ⟨hActive, hEdit, _, _⟩ := BalancedStatus.eraseAt_spec h _ hIndex
    have hShort : edit.out.lines = pre ++ removed ++ post := by
      rw [hEdit, he, List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self]
      simp [List.append_assoc]
    obtain ⟨hRest, hRestLines, hRestAnswer⟩ := ih ⟨edit.out, writeAnswer s.answers u answer⟩ hActive hShort
    simp only [List.length_cons, prune, hRead]
    refine ⟨hRest, hRestLines, ?_⟩
    intro v
    rw [hRestAnswer v, get_writeAnswer]
    by_cases hv : v ∈ removed <;> by_cases he : v = u <;> simp [hv, he]

private theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (((Nat.le_log2 ha).mp le_rfl).trans h)

private theorem prune_steps (P : Input n) (answer : Entry n) (s : Status n)
    (pre removed post : List (Fin n)) (h : Balanced P s.active)
    (hLines : s.active.lines = pre ++ removed ++ post) :
    (prune P answer pre.length removed.length s).steps ≤
      (560 * (size s.active).log2 + 400) * removed.length + 8 := by
  induction removed generalizing s with
  | nil => simp [prune]
  | cons u removed ih =>
    have he : s.active.lines = pre ++ u :: (removed ++ post) := by simpa [List.append_assoc] using hLines
    have hIndex : pre.length < size s.active := by rw [h.size_eq, he]; simp
    have hRead : (atRank s.active pre.length).out = some u := by
      rw [BalancedStatus.atRank_spec h, he, List.getElem?_append_right le_rfl]
      simp
    let edit := eraseAt P s.active pre.length
    obtain ⟨hActive, hEdit, _, _⟩ := BalancedStatus.eraseAt_spec h _ hIndex
    have hShort : edit.out.lines = pre ++ removed ++ post := by
      rw [hEdit, he, List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self]
      simp [List.append_assoc]
    have hSize : size edit.out ≤ size s.active := by
      rw [hActive.size_eq, h.size_eq, hShort, he]
      simp only [List.length_append, List.length_cons]
      omega
    have hLog := log_mono hSize
    have hRest := ih ⟨edit.out, writeAnswer s.answers u answer⟩ hActive hShort
    have hCoeff : 560 * (size edit.out).log2 + 400 ≤ 560 * (size s.active).log2 + 400 := by omega
    have hRest' : (prune P answer pre.length removed.length ⟨edit.out, writeAnswer s.answers u answer⟩).steps ≤
        (560 * (size s.active).log2 + 400) * removed.length + 8 := by
      exact hRest.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hCoeff) _)
    have hReadSteps := BalancedStatus.atRank_steps_log h pre.length
    have hEditSteps := BalancedStatus.eraseAt_steps_log h pre.length
    simp only [List.length_cons, prune, hRead, Nat.mul_succ]
    change (atRank s.active pre.length).steps + edit.steps +
      (prune P answer pre.length removed.length ⟨edit.out, writeAnswer s.answers u answer⟩).steps + 24 ≤ _
    change edit.steps ≤ _ at hEditSteps
    omega

/-- Resolve the whole maximal equal-height block of a cached meeting. Two
    rank searches locate its boundaries, and erasures keep its first line. -/
def collide (P : Input n) (m : Meeting n) (s : Status n) : Counted (Status n) :=
  let y := lineAt P m.pair.1 m.time
  let lo := rank (lessHeight P m.time y) 32 s.active
  let hi := rank (leHeight P m.time y) 32 s.active
  let first := atRank s.active lo.out
  match first.out with
  | none => ⟨s, lo.steps + hi.steps + first.steps + 16⟩
  | some u =>
    let result := prune P ⟨(m.time : ℝ), some u⟩ (lo.out + 1) (hi.out - lo.out - 1) s
    ⟨result.out, lo.steps + hi.steps + first.steps + result.steps + 16⟩

/-- The dynamic meeting step erases exactly the nonrepresentative lines of
    one maximal block. Its charge depends only on the number of removed lines
    and the logarithm of the current status size. -/
theorem collide_spec {P : Input n} {m : Meeting n} {s : Status n} (h : Balanced P s.active)
    (hMeeting : s.active.root.next = some m) (hBefore : s.active.lines.Pairwise (Before P m.time)) :
    ∃ pre keep removed post,
      s.active.lines = pre ++ (keep :: removed) ++ post ∧ removed ≠ [] ∧
      (∀ u ∈ pre, lineAt P u m.time < lineAt P m.pair.1 m.time) ∧
      (∀ u ∈ keep :: removed, lineAt P u m.time = lineAt P m.pair.1 m.time) ∧
      (∀ u ∈ post, lineAt P m.pair.1 m.time < lineAt P u m.time) ∧
      (∀ u ∈ removed, (P.pt keep).1 < (P.pt u).1) ∧
      Balanced P (collide P m s).out.active ∧ (collide P m s).out.active.lines = pre ++ [keep] ++ post ∧
      (∀ u, get (collide P m s).out.answers u =
        if u ∈ removed then some ⟨(m.time : ℝ), some keep⟩ else get s.answers u) ∧
      (collide P m s).steps ≤ (560 * (size s.active).log2 + 400) * removed.length +
        (304 * (size s.active).log2 + 200) := by
  let y := lineAt P m.pair.1 m.time
  have hOrder := hBefore.imp (fun h => h.1)
  obtain ⟨pre, block, post, hLines, hlo, hhi, hPre, hBlock, hPost⟩ :=
    height_partition P m.time y s.active.lines hOrder
  obtain ⟨hmAdj, hmValue⟩ := (MeetingTree.root_spec h.valid).2.2.2 m hMeeting
  have hmRight : Directions.Rightward P m.pair := by
    by_contra hFalse
    have hFalse' : ¬ (P.pt m.pair.1).1 < (P.pt m.pair.2).1 := hFalse
    simp [MeetingTree.meeting, hFalse'] at hmValue
  have hSlope : Directions.edgeSlope P m.pair = m.time := by
    have hmRight' : (P.pt m.pair.1).1 < (P.pt m.pair.2).1 := hmRight
    have he : some (⟨m.pair, Directions.edgeSlope P m.pair⟩ : Meeting n) = some m := by
      simpa [MeetingTree.meeting, hmRight'] using hmValue
    exact congrArg Meeting.time (Option.some.inj he)
  have hTie : lineAt P m.pair.2 m.time = y := ((ChainReplacement.meeting_iff hmRight).mpr hSlope).symm
  have hAdj : (m.pair.1, m.pair.2) ∈ MeetingTree.neighbors s.active.lines := hmAdj
  obtain ⟨before, after, hPair⟩ := MeetingTree.neighbors_mem.mp hAdj
  have hInBlock (v : Fin n) (hv : v ∈ s.active.lines) (ht : lineAt P v m.time = y) : v ∈ block := by
    rw [hLines] at hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact (((hPre v hv).ne) ht).elim
      · exact hv
    · exact (((hPost v hv).ne) ht.symm).elim
  have hOne := hInBlock m.pair.1 (by rw [hPair]; simp) rfl
  have hTwo := hInBlock m.pair.2 (by rw [hPair]; simp) hTie
  cases block with
  | nil => simp at hOne
  | cons keep removed =>
    have hContinue : removed ≠ [] := by
      rintro rfl
      have hE : m.pair.1 = m.pair.2 := (List.mem_singleton.mp hOne).trans (List.mem_singleton.mp hTwo).symm
      change (P.pt m.pair.1).1 < (P.pt m.pair.2).1 at hmRight
      rw [hE] at hmRight
      exact (lt_irrefl _) hmRight
    have hSub : (keep :: removed).Sublist s.active.lines := by
      rw [hLines, List.append_assoc]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    have hKeep : ∀ u ∈ removed, (P.pt keep).1 < (P.pt u).1 := by
      intro u hu
      have hY := (hBlock keep (by simp)).trans (hBlock u (List.mem_cons_of_mem _ hu)).symm
      exact ((List.pairwise_cons.mp (hBefore.sublist hSub)).1 u hu).2 hY
    have hloOrd : s.active.lines.Pairwise fun a b =>
        lessHeight P m.time y b = true → lessHeight P m.time y a = true := by
      apply hBefore.imp
      intro a b hab ht
      have hl : lineAt P a m.time ≤ lineAt P b m.time := hab.1
      exact decide_eq_true (hl.trans_lt (of_decide_eq_true ht))
    have hhiOrd : s.active.lines.Pairwise fun a b =>
        leHeight P m.time y b = true → leHeight P m.time y a = true := by
      apply hBefore.imp
      intro a b hab ht
      have hl : lineAt P a m.time ≤ lineAt P b m.time := hab.1
      exact decide_eq_true (hl.trans (of_decide_eq_true ht))
    let lo := rank (lessHeight P m.time y) 32 s.active
    let hi := rank (leHeight P m.time y) 32 s.active
    have hLo : lo.out = pre.length := (BalancedStatus.rank_spec h _ 32 hloOrd).trans hlo.symm
    have hHi : hi.out = pre.length + (keep :: removed).length :=
      (BalancedStatus.rank_spec h _ 32 hhiOrd).trans hhi.symm
    have hRead : (atRank s.active lo.out).out = some keep := by
      rw [hLo, BalancedStatus.atRank_spec h, hLines, List.append_assoc, List.getElem?_append_right le_rfl]
      simp
    have hCount : hi.out - lo.out - 1 = removed.length := by
      rw [hHi, hLo, List.length_cons]
      omega
    have hIndex : lo.out + 1 = (pre ++ [keep]).length := by simp [hLo]
    have hLines' : s.active.lines = (pre ++ [keep]) ++ removed ++ post := by
      simpa [List.append_assoc] using hLines
    let edited := prune P ⟨(m.time : ℝ), some keep⟩ (pre ++ [keep]).length removed.length s
    obtain ⟨hNew, hNewLines, hSaved⟩ := prune_spec P ⟨(m.time : ℝ), some keep⟩ s (pre ++ [keep]) removed post h hLines'
    have hRead' := hRead
    have hCount' := hCount
    have hIndex' := hIndex
    dsimp only [lo, hi, y] at hRead' hCount' hIndex'
    have hOut : (collide P m s).out = edited.out := by
      simp only [collide, hRead', hCount', hIndex', edited]
    have hCost : (collide P m s).steps = lo.steps + hi.steps + (atRank s.active lo.out).steps + edited.steps + 16 := by
      simp only [collide, hRead', hCount', hIndex', edited, lo, hi, y]
    have hReadCost := BalancedStatus.atRank_steps_log h lo.out
    have hLoCost : lo.steps ≤ 128 * (size s.active).log2 + 72 := by
      have hc := BalancedStatus.rank_steps_log h (lessHeight P m.time y) 32
      change lo.steps ≤ (32 + 32) * (2 * (size s.active).log2 + 1) + 8 at hc
      omega
    have hHiCost : hi.steps ≤ 128 * (size s.active).log2 + 72 := by
      have hc := BalancedStatus.rank_steps_log h (leHeight P m.time y) 32
      change hi.steps ≤ (32 + 32) * (2 * (size s.active).log2 + 1) + 8 at hc
      omega
    have hEditCost : edited.steps ≤ (560 * (size s.active).log2 + 400) * removed.length + 8 :=
      prune_steps P ⟨(m.time : ℝ), some keep⟩ s (pre ++ [keep]) removed post h hLines'
    refine ⟨pre, keep, removed, post, hLines, hContinue, hPre, hBlock, hPost, hKeep, ?_, ?_, ?_, ?_⟩
    · rw [hOut]; exact hNew
    · rw [hOut]; exact hNewLines
    · rw [hOut]; exact hSaved
    · rw [hCost]; omega

end ConvexLean.StatusEvents

namespace ConvexLean.StatusEvents

open BalancedStatus (rank insertAt atRank rank_test_ref)
open ChainReplacement (lineAt)
open MeetingTree (After Meeting Tree)
open Cost (Counted)

variable {n : ℕ}

def insertWith (P : Input n) (u : Fin n) (test : Fin n → Bool) (charge : ℕ) (tree : Tree n) : Counted (Tree n) :=
  let index := rank test charge tree
  let edit := insertAt P u tree index.out
  ⟨edit.out, index.steps + edit.steps + 12⟩

theorem insertWith_ref (P : Input n) (time : ℝ) (u : Fin n) (test : Fin n → Bool) (charge : ℕ) (tree : Tree n)
    (hTest : ∀ v, test v = true ↔ After P time v u) (k : ℕ) (hk : 1 ≤ k) (hFee : charge+16 ≤ k*(40+16)) :
    (insertWith P u test charge tree).out = (insertActive P time u tree).out ∧
      (insertWith P u test charge tree).steps ≤ k*(insertActive P time u tree).steps := by
  let oldTest := fun v => comesBefore P time v u
  have hPred (v : Fin n) : test v = oldTest v := Bool.eq_iff_iff.mpr ((hTest v).trans comesBefore_iff.symm)
  obtain ⟨hRank, hCost⟩ := rank_test_ref test oldTest hPred charge 40 k hk hFee tree
  let new := rank test charge tree
  let old := rank oldTest 40 tree
  let edit := insertAt P u tree old.out
  have hIndex : new.out = old.out := hRank
  have hNew : new.steps ≤ k * old.steps := hCost
  have hEdit : edit.steps ≤ k * edit.steps := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right edit.steps hk
  change (insertAt P u tree new.out).out = edit.out ∧
    new.steps + (insertAt P u tree new.out).steps + 12 ≤ k * (old.steps + edit.steps + 12)
  rw [hIndex]
  change edit.out = edit.out ∧ new.steps + edit.steps + 12 ≤ k * (old.steps + edit.steps + 12)
  exact ⟨rfl, by simp only [Nat.mul_add]; omega⟩

def collideWith (P : Input n) (m : Meeting n) (s : Status n) (loTest hiTest : Fin n → Bool) (loFee hiFee : ℕ) : Counted (Status n) :=
  let lo := rank loTest loFee s.active
  let hi := rank hiTest hiFee s.active
  let first := atRank s.active lo.out
  match first.out with
  | none => ⟨s, lo.steps + hi.steps + first.steps + 16⟩
  | some u =>
    let result := prune P ⟨(m.time : ℝ), some u⟩ (lo.out+1) (hi.out-lo.out-1) s
    ⟨result.out, lo.steps + hi.steps + first.steps + result.steps + 16⟩

theorem collideWith_ref (P : Input n) (m : Meeting n) (s : Status n) (loTest hiTest : Fin n → Bool) (loFee hiFee : ℕ)
    (hLo : ∀ v, loTest v = true ↔ lineAt P v m.time < lineAt P m.pair.1 m.time)
    (hHi : ∀ v, hiTest v = true ↔ lineAt P v m.time ≤ lineAt P m.pair.1 m.time)
    (k : ℕ) (hk : 1 ≤ k) (hLoFee : loFee+16 ≤ k*(32+16)) (hHiFee : hiFee+16 ≤ k*(32+16)) :
    (collideWith P m s loTest hiTest loFee hiFee).out = (collide P m s).out ∧
      (collideWith P m s loTest hiTest loFee hiFee).steps ≤ k*(collide P m s).steps := by
  let lo := rank loTest loFee s.active
  let hi := rank hiTest hiFee s.active
  let target := lineAt P m.pair.1 m.time
  let oldLo := rank (lessHeight P m.time target) 32 s.active
  let oldHi := rank (leHeight P m.time target) 32 s.active
  have hPredL (v : Fin n) : loTest v = lessHeight P m.time target v := by
    apply Bool.eq_iff_iff.mpr
    simpa only [lessHeight, target, decide_eq_true_eq] using (hLo v)
  have hPredH (v : Fin n) : hiTest v = leHeight P m.time target v := by
    apply Bool.eq_iff_iff.mpr
    simpa only [leHeight, target, decide_eq_true_eq] using (hHi v)
  have hhL := rank_test_ref loTest _ hPredL loFee 32 k hk hLoFee s.active
  have hhH := rank_test_ref hiTest _ hPredH hiFee 32 k hk hHiFee s.active
  have hL : lo.out = oldLo.out := hhL.1
  have hH : hi.out = oldHi.out := hhH.1
  have hcL : lo.steps ≤ k * oldLo.steps := hhL.2
  have hcH : hi.steps ≤ k * oldHi.steps := hhH.2
  let read := atRank s.active oldLo.out
  have hRead : read.steps ≤ k*read.steps := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right read.steps hk
  change (collideWith P m s loTest hiTest loFee hiFee).out = _ ∧ _
  unfold collideWith collide
  dsimp only
  generalize hM : (atRank s.active (rank loTest loFee s.active).out).out = newFirst
  generalize hN : (atRank s.active (rank (lessHeight P m.time (lineAt P m.pair.1 m.time)) 32 s.active).out).out = oldFirst
  have hReads : newFirst = oldFirst := by rw [← hM, ← hN]; exact congrArg (fun idx => (atRank s.active idx).out) hL
  rw [hReads]
  cases oldFirst with
  | none =>
    dsimp only
    refine ⟨rfl, ?_⟩
    change lo.steps + hi.steps + (atRank s.active lo.out).steps + 16 ≤ k*(oldLo.steps + oldHi.steps + read.steps + 16)
    rw [hL]
    change lo.steps + hi.steps + read.steps + 16 ≤ k*(oldLo.steps + oldHi.steps + read.steps + 16)
    simp only [Nat.mul_add]
    omega
  | some u =>
    dsimp only
    let edit := prune P ⟨(m.time : ℝ), some u⟩ (oldLo.out+1) (oldHi.out-oldLo.out-1) s
    change (prune P ⟨(m.time : ℝ), some u⟩ (lo.out+1) (hi.out-lo.out-1) s).out = edit.out ∧
      lo.steps + hi.steps + (atRank s.active lo.out).steps +
        (prune P ⟨(m.time : ℝ), some u⟩ (lo.out+1) (hi.out-lo.out-1) s).steps + 16 ≤
          k*(oldLo.steps + oldHi.steps + read.steps + edit.steps + 16)
    rw [hL, hH]
    change edit.out = edit.out ∧ lo.steps + hi.steps + read.steps + edit.steps + 16 ≤
      k*(oldLo.steps + oldHi.steps + read.steps + edit.steps + 16)
    have hEdit : edit.steps ≤ k*edit.steps := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right edit.steps hk
    simp only [true_and, Nat.mul_add]
    omega

end ConvexLean.StatusEvents

namespace ConvexLean.StatusEvents

open BalancedStatus (rank rank_test_ref insertAt insertAtWith insertAtWith_ref atRank eraseAt eraseAtWith eraseAtWith_ref)
open MeetingTree (After Meeting Tree Valid join)
open ChainReplacement (Entry lineAt)
open Cost (Counted)

variable {n : ℕ}

private def pruneWith (rebuild : Tree n → Tree n → Counted (Tree n)) (answer : Entry n) (index : ℕ) :
    ℕ → Status n → Counted (Status n)
  | 0, s => ⟨s, 8⟩
  | count + 1, s =>
    let next := atRank s.active index
    match next.out with
    | none => ⟨s, next.steps + 8⟩
    | some u =>
      let edit := eraseAtWith rebuild s.active index
      let rest := pruneWith rebuild answer index count ⟨edit.out, writeAnswer s.answers u answer⟩
      ⟨rest.out, next.steps + edit.steps + rest.steps + 24⟩

private theorem pruneWith_ref {P : Input n} (rebuild : Tree n → Tree n → Counted (Tree n))
    (hOut : ∀ {a b}, Valid P a → Valid P b → (rebuild a b).out = join P a b)
    (hFee : ∀ a b, (rebuild a b).steps ≤ 4200000) (answer : Entry n) (index count : ℕ) (s : Status n)
    (hs : Valid P s.active) :
    (pruneWith rebuild answer index count s).out = (prune P answer index count s).out ∧
      (pruneWith rebuild answer index count s).steps ≤ 100000*(prune P answer index count s).steps := by
  induction count generalizing s with
  | zero => exact ⟨rfl, by change 8 ≤ 100000*8; decide⟩
  | succ count ih =>
    let next := atRank s.active index
    cases hNext : (atRank s.active index).out with
    | none =>
      simp only [pruneWith, prune, hNext]
      exact ⟨True.intro, by simp only [Nat.mul_add]; omega⟩
    | some u =>
      let edit := eraseAtWith rebuild s.active index
      let oldEdit := eraseAt P s.active index
      obtain ⟨hEdit, hValid, hCost⟩ := eraseAtWith_ref rebuild hOut hFee hs index
      let oldState : Status n := ⟨oldEdit.out, writeAnswer s.answers u answer⟩
      obtain ⟨hRest, hRestCost⟩ := ih oldState hValid
      simp only [pruneWith, prune, hNext, hEdit]
      change (pruneWith rebuild answer index count oldState).out = (prune P answer index count oldState).out ∧
        next.steps + edit.steps + (pruneWith rebuild answer index count oldState).steps + 24 ≤
          100000*(next.steps + oldEdit.steps + (prune P answer index count oldState).steps + 24)
      have hEditFee : edit.steps ≤ 100000*oldEdit.steps := hCost
      exact ⟨hRest, by simp only [Nat.mul_add]; omega⟩

def insertWithEdits (rebuild : Tree n → Tree n → Counted (Tree n)) (u : Fin n) (test : Fin n → Bool)
    (charge : ℕ) (tree : Tree n) : Counted (Tree n) :=
  let index := rank test charge tree
  let edit := insertAtWith rebuild u tree index.out
  ⟨edit.out, index.steps + edit.steps + 12⟩

theorem insertWithEdits_ref {P : Input n} (rebuild : Tree n → Tree n → Counted (Tree n))
    (hOut : ∀ {a b}, Valid P a → Valid P b → (rebuild a b).out = join P a b)
    (hFee : ∀ a b, (rebuild a b).steps ≤ 4200000) (time : ℝ) (u : Fin n) (test : Fin n → Bool)
    (charge : ℕ) (tree : Tree n) (ht : Valid P tree) (hTest : ∀ v, test v = true ↔ After P time v u)
    (hCharge : charge+16 ≤ 100000*(40+16)) :
    (insertWithEdits rebuild u test charge tree).out = (insertActive P time u tree).out ∧
      (insertWithEdits rebuild u test charge tree).steps ≤ 100000*(insertActive P time u tree).steps := by
  let oldTest := fun v => comesBefore P time v u
  have hPred (v : Fin n) : test v = oldTest v := Bool.eq_iff_iff.mpr ((hTest v).trans comesBefore_iff.symm)
  obtain ⟨hRank, hCost⟩ := rank_test_ref test oldTest hPred charge 40 100000 (by decide) hCharge tree
  let new := rank test charge tree
  let old := rank oldTest 40 tree
  let newEdit := insertAtWith rebuild u tree old.out
  let oldEdit := insertAt P u tree old.out
  have hIndex : new.out = old.out := hRank
  have hNew : new.steps ≤ 100000 * old.steps := hCost
  obtain ⟨hEdit, _, hEditCost⟩ := insertAtWith_ref rebuild hOut hFee u ht old.out
  change (insertAtWith rebuild u tree new.out).out = oldEdit.out ∧
    new.steps + (insertAtWith rebuild u tree new.out).steps + 12 ≤ 100000 * (old.steps + oldEdit.steps + 12)
  rw [hIndex]
  change newEdit.out = oldEdit.out ∧ new.steps + newEdit.steps + 12 ≤ 100000 * (old.steps + oldEdit.steps + 12)
  have hCostEdit : newEdit.steps ≤ 100000*oldEdit.steps := hEditCost
  exact ⟨hEdit, by simp only [Nat.mul_add]; omega⟩

def collideWithEdits (rebuild : Tree n → Tree n → Counted (Tree n)) (m : Meeting n) (s : Status n) (loTest hiTest : Fin n → Bool) (loFee hiFee : ℕ) : Counted (Status n) :=
  let lo := rank loTest loFee s.active
  let hi := rank hiTest hiFee s.active
  let first := atRank s.active lo.out
  match first.out with
  | none => ⟨s, lo.steps + hi.steps + first.steps + 16⟩
  | some u =>
    let result := pruneWith rebuild ⟨(m.time : ℝ), some u⟩ (lo.out+1) (hi.out-lo.out-1) s
    ⟨result.out, lo.steps + hi.steps + first.steps + result.steps + 16⟩

theorem collideWithEdits_ref {P : Input n} (rebuild : Tree n → Tree n → Counted (Tree n))
    (hOut : ∀ {a b}, Valid P a → Valid P b → (rebuild a b).out = join P a b)
    (hFee : ∀ a b, (rebuild a b).steps ≤ 4200000) (m : Meeting n) (s : Status n) (loTest hiTest : Fin n → Bool) (loFee hiFee : ℕ)
    (hLo : ∀ v, loTest v = true ↔ lineAt P v m.time < lineAt P m.pair.1 m.time)
    (hHi : ∀ v, hiTest v = true ↔ lineAt P v m.time ≤ lineAt P m.pair.1 m.time)
    (hs : Valid P s.active) (hLoFee : loFee+16 ≤ 100000*(32+16)) (hHiFee : hiFee+16 ≤ 100000*(32+16)) :
    (collideWithEdits rebuild m s loTest hiTest loFee hiFee).out = (collide P m s).out ∧
      (collideWithEdits rebuild m s loTest hiTest loFee hiFee).steps ≤ 100000*(collide P m s).steps := by
  let lo := rank loTest loFee s.active
  let hi := rank hiTest hiFee s.active
  let target := lineAt P m.pair.1 m.time
  let oldLo := rank (lessHeight P m.time target) 32 s.active
  let oldHi := rank (leHeight P m.time target) 32 s.active
  have hPredL (v : Fin n) : loTest v = lessHeight P m.time target v := by
    apply Bool.eq_iff_iff.mpr
    simpa only [lessHeight, target, decide_eq_true_eq] using (hLo v)
  have hPredH (v : Fin n) : hiTest v = leHeight P m.time target v := by
    apply Bool.eq_iff_iff.mpr
    simpa only [leHeight, target, decide_eq_true_eq] using (hHi v)
  have hhL := rank_test_ref loTest _ hPredL loFee 32 100000 (by decide) hLoFee s.active
  have hhH := rank_test_ref hiTest _ hPredH hiFee 32 100000 (by decide) hHiFee s.active
  have hL : lo.out = oldLo.out := hhL.1
  have hH : hi.out = oldHi.out := hhH.1
  have hcL : lo.steps ≤ 100000 * oldLo.steps := hhL.2
  have hcH : hi.steps ≤ 100000 * oldHi.steps := hhH.2
  let read := atRank s.active oldLo.out
  change (collideWithEdits rebuild m s loTest hiTest loFee hiFee).out = _ ∧ _
  unfold collideWithEdits collide
  dsimp only
  generalize hM : (atRank s.active (rank loTest loFee s.active).out).out = newFirst
  generalize hN : (atRank s.active (rank (lessHeight P m.time (lineAt P m.pair.1 m.time)) 32 s.active).out).out = oldFirst
  have hReads : newFirst = oldFirst := by rw [← hM, ← hN]; exact congrArg (fun idx => (atRank s.active idx).out) hL
  rw [hReads]
  cases oldFirst with
  | none =>
    dsimp only
    refine ⟨rfl, ?_⟩
    change lo.steps + hi.steps + (atRank s.active lo.out).steps + 16 ≤ 100000*(oldLo.steps + oldHi.steps + read.steps + 16)
    rw [hL]
    change lo.steps + hi.steps + read.steps + 16 ≤ 100000*(oldLo.steps + oldHi.steps + read.steps + 16)
    simp only [Nat.mul_add]
    omega
  | some u =>
    dsimp only
    let edit := prune P ⟨(m.time : ℝ), some u⟩ (oldLo.out+1) (oldHi.out-oldLo.out-1) s
    change (pruneWith rebuild ⟨(m.time : ℝ), some u⟩ (lo.out+1) (hi.out-lo.out-1) s).out = edit.out ∧
      lo.steps + hi.steps + (atRank s.active lo.out).steps +
        (pruneWith rebuild ⟨(m.time : ℝ), some u⟩ (lo.out+1) (hi.out-lo.out-1) s).steps + 16 ≤
          100000*(oldLo.steps + oldHi.steps + read.steps + edit.steps + 16)
    rw [hL, hH]
    let newEdit := pruneWith rebuild ⟨(m.time : ℝ), some u⟩ (oldLo.out+1) (oldHi.out-oldLo.out-1) s
    change newEdit.out = edit.out ∧ lo.steps + hi.steps + read.steps + newEdit.steps + 16 ≤
      100000*(oldLo.steps + oldHi.steps + read.steps + edit.steps + 16)
    have hEdit := pruneWith_ref rebuild hOut hFee ⟨(m.time : ℝ), some u⟩ (oldLo.out+1) (oldHi.out-oldLo.out-1) s hs
    have hEditFee : newEdit.steps ≤ 100000*edit.steps := hEdit.2
    exact ⟨hEdit.1, by simp only [Nat.mul_add]; omega⟩

end ConvexLean.StatusEvents
