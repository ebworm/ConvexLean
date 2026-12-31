import ConvexLean.IntervalAgenda
import ConvexLean.LocalPacking

/-! Each internal vertex contributes its two strict incident slopes. The
    emission walks the list of chain occurrences and each chain once. -/
noncomputable section
namespace ConvexLean.IntervalEndpoints

open Cost (Counted)
open ChainReplacement (Edge key)
open Directions (edgeSlope)
open IntervalActive (Id)
open StartWindows (Mark RoundChoice)

variable {m n : Nat}

def TurnInterval (P : Input n) (es : List (Edge n)) (a : Interval m n) : Prop :=
  ∃ pre e f post, es = pre ++ e :: f :: post ∧ a.point = e.2 ∧ a.low = edgeSlope P e ∧ a.high = edgeSlope P f

private def emitOne (P : Input n) (id : Id m) (tail : List (Interval m n)) :
    List (Edge n) → Counted (List (Interval m n))
  | e :: f :: rest =>
    let more := emitOne P id tail (f :: rest)
    ⟨⟨id, e.2, edgeSlope P e, edgeSlope P f⟩ :: more.out, more.steps + 28⟩
  | _ => ⟨tail, 4⟩

private theorem emitOne_steps (P : Input n) (id : Id m) (tail : List (Interval m n)) (es : List (Edge n)) :
    (emitOne P id tail es).steps ≤ 28 * es.length + 4 := by
  induction es with
  | nil => simp [emitOne]
  | cons e rest ih =>
    cases rest with
    | nil => simp [emitOne]
    | cons f rest =>
      simp only [emitOne, List.length_cons, Nat.mul_succ] at ih ⊢
      omega

private theorem emitOne_append (P : Input n) (id : Id m) (tail : List (Interval m n)) (es : List (Edge n)) :
    (emitOne P id tail es).out = (emitOne P id [] es).out ++ tail := by
  induction es with
  | nil => rfl
  | cons e rest ih => cases rest with
    | nil => rfl
    | cons f rest => exact congrArg (⟨id, e.2, edgeSlope P e, edgeSlope P f⟩ :: ·) ih

private theorem emitOne_length (P : Input n) (id : Id m) (tail : List (Interval m n)) (es : List (Edge n)) :
    (emitOne P id tail es).out.length ≤ es.length + tail.length := by
  induction es with
  | nil => simp [emitOne]
  | cons e rest ih => cases rest with
    | nil => simp [emitOne]
    | cons f rest => simp only [emitOne, List.length_cons] at ih ⊢; omega

private theorem emitOne_mem (P : Input n) (id : Id m) (tail : List (Interval m n)) (es : List (Edge n))
    (a : Interval m n) : a ∈ (emitOne P id tail es).out ↔ a ∈ tail ∨ a.occurrence = id ∧ TurnInterval P es a := by
  induction es with
  | nil =>
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, pre, e, f, post, h, _⟩)
      · exact h
      · simp at h
  | cons e rest ih =>
    cases rest with
    | nil =>
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, pre, f, g, post, he, _⟩)
        · exact h
        · have hLen := congrArg List.length he
          simp at hLen
          omega
    | cons f rest =>
      simp only [emitOne, List.mem_cons, ih]
      constructor
      · rintro (rfl | hTail | ⟨hId, pre, u, v, post, he, hPoint, hLo, hHi⟩)
        · exact Or.inr ⟨rfl, [], e, f, rest, rfl, rfl, rfl, rfl⟩
        · exact Or.inl hTail
        · exact Or.inr ⟨hId, e :: pre, u, v, post, congrArg (e :: ·) he, hPoint, hLo, hHi⟩
      · rintro (hTail | ⟨hId, pre, u, v, post, he, hPoint, hLo, hHi⟩)
        · exact Or.inr (Or.inl hTail)
        · cases pre with
          | nil =>
            obtain ⟨rfl, rfl, _⟩ := show e = u ∧ f = v ∧ rest = post by simpa using he
            exact Or.inl (by cases a; simp_all)
          | cons j js => exact Or.inr (Or.inr ⟨hId, js, u, v, post, (List.cons.inj he).2, hPoint, hLo, hHi⟩)

private theorem emitOne_points (P : Input n) (id : Id m) (es : List (Edge n)) :
    ((emitOne P id [] es).out.map Interval.point).Sublist (es.map Prod.snd) := by
  induction es with
  | nil => exact List.Sublist.slnil
  | cons e rest ih =>
    cases rest with
    | nil => exact List.nil_sublist _
    | cons f fs => exact ih.cons_cons e.2

private def emitRows (P : Input n) (offset : Nat) (rows : List (RoundChoice n)) (h : offset + rows.length ≤ m) :
    Counted (List (Interval m n)) :=
  match rows with
  | [] => ⟨[], 4⟩
  | c :: cs =>
    let id : Id m := ⟨offset, by simp only [List.length_cons] at h; omega⟩
    let rest := emitRows P (offset + 1) cs (by simp only [List.length_cons] at h; omega)
    let row := emitOne P id rest.out c.chosen.edges
    ⟨row.out, rest.steps + row.steps + 16⟩

private theorem emitRows_spec (P : Input n) (offset : Nat) (rows : List (RoundChoice n)) (h : offset + rows.length ≤ m)
    (a : Interval m n) : a ∈ (emitRows P offset rows h).out ↔
      ∃ (j : Nat) (hj : j < rows.length), a.occurrence.val = offset + j ∧ TurnInterval P rows[j].chosen.edges a := by
  induction rows generalizing offset with
  | nil => simp [emitRows]
  | cons c cs ih =>
    simp only [emitRows, emitOne_mem, ih]
    constructor
    · rintro (⟨j, hj, hId, hTurn⟩ | ⟨hId, hTurn⟩)
      · exact ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, hTurn⟩
      · exact ⟨0, by simp, congrArg Fin.val hId, hTurn⟩
    · rintro ⟨j, hj, hId, hTurn⟩
      cases j with
      | zero => exact Or.inr ⟨Fin.ext hId, hTurn⟩
      | succ j => exact Or.inl ⟨j, by simpa using hj, by omega, hTurn⟩

private theorem emitRows_steps (P : Input n) (t offset : Nat) (rows : List (RoundChoice n))
    (h : offset + rows.length ≤ m) (ht : ∀ c ∈ rows, c.chosen.edges.length ≤ t) :
    (emitRows P offset rows h).steps ≤ (28 * t + 20) * rows.length + 4 := by
  induction rows generalizing offset with
  | nil => simp [emitRows]
  | cons c cs ih =>
    have hc := ht c List.mem_cons_self
    let rest := emitRows (m := m) P (offset + 1) cs (by simp only [List.length_cons] at h; omega)
    let id : Fin m := ⟨offset, by simp only [List.length_cons] at h; omega⟩
    have hRest := ih (offset + 1) (by simp only [List.length_cons] at h; omega)
      (fun a ha => ht a (List.mem_cons_of_mem _ ha))
    have hOne := (emitOne_steps P id rest.out c.chosen.edges).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 28 hc) 4)
    change rest.steps ≤ _ at hRest
    change rest.steps + (emitOne P id rest.out c.chosen.edges).steps + 16 ≤ _
    rw [List.length_cons, Nat.mul_succ]
    omega

private theorem emitRows_length (P : Input n) (t offset : Nat) (rows : List (RoundChoice n))
    (h : offset + rows.length ≤ m) (ht : ∀ c ∈ rows, c.chosen.edges.length ≤ t) :
    (emitRows P offset rows h).out.length ≤ t * rows.length := by
  induction rows generalizing offset with
  | nil => simp [emitRows]
  | cons c cs ih =>
    let rest := emitRows (m := m) P (offset + 1) cs (by simp only [List.length_cons] at h; omega)
    let id : Fin m := ⟨offset, by simp only [List.length_cons] at h; omega⟩
    have hRest := ih (offset + 1) (by simp only [List.length_cons] at h; omega)
      (fun a ha => ht a (List.mem_cons_of_mem _ ha))
    have hOne := emitOne_length P id rest.out c.chosen.edges
    have hc := ht c List.mem_cons_self
    change rest.out.length ≤ _ at hRest
    change (emitOne P id rest.out c.chosen.edges).out.length ≤ _
    rw [List.length_cons, Nat.mul_succ]
    omega

def poolIntervals (P : Input n) (pool : List (RoundChoice n)) : Counted (List (Interval pool.length n)) :=
  let init := emitRows P 0 pool (by simp)
  ⟨init.out, init.steps + 8 * pool.length + 4⟩

theorem poolIntervals_cost (P : Input n) (t : Nat) (pool : List (RoundChoice n))
    (ht : ∀ c ∈ pool, c.chosen.edges.length ≤ t) :
    (poolIntervals P pool).out.length ≤ t * pool.length ∧
      (poolIntervals P pool).steps ≤ (28 * t + 28) * pool.length + 8 := by
  refine ⟨emitRows_length P t 0 pool _ ht, ?_⟩
  have h := emitRows_steps P t 0 pool (m := pool.length) (by simp) ht
  simp only [poolIntervals, Nat.add_mul]
  simp only [Nat.add_mul] at h
  omega

theorem poolIntervals_mem (P : Input n) (pool : List (RoundChoice n)) (a : Interval pool.length n) :
    a ∈ (poolIntervals P pool).out ↔ TurnInterval P pool[a.occurrence.val].chosen.edges a := by
  rw [poolIntervals, emitRows_spec]
  constructor
  · rintro ⟨j, hj, hId, hTurn⟩
    have he : a.occurrence.val = j := by simpa using hId
    simpa [he] using hTurn
  · intro hTurn
    exact ⟨a.occurrence.val, a.occurrence.isLt, by simp, hTurn⟩

private theorem nodup_of_map {A B : Type} {f : A → B} {xs : List A} (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    obtain ⟨hNo, ht⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hNo (List.mem_map.mpr ⟨a, hm, rfl⟩), ih ht⟩

private theorem eq_of_same_map {A B : Type} {f : A → B} {xs : List A} (h : (xs.map f).Nodup)
    {a b : A} (ha : a ∈ xs) (hb : b ∈ xs) (he : f a = f b) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    obtain ⟨hNo, hRest⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl | hA
    · rcases List.mem_cons.mp hb with rfl | hB
      · rfl
      · exact (hNo (List.mem_map.mpr ⟨b, hB, he.symm⟩)).elim
    · rcases List.mem_cons.mp hb with rfl | hB
      · exact (hNo (List.mem_map.mpr ⟨a, hA, he⟩)).elim
      · exact ih hRest hA hB

private theorem emitRows_nodup (P : Input n) (rows : List (RoundChoice n)) (offset : Nat)
    (h : offset + rows.length ≤ m) (hn : ∀ c ∈ rows, (c.chosen.edges.map Prod.snd).Nodup) :
    (emitRows P offset rows h).out.Nodup := by
  induction rows generalizing offset with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    let rest := emitRows (m := m) P (offset + 1) cs (by simp only [List.length_cons] at h; omega)
    let id : Fin m := ⟨offset, by simp only [List.length_cons] at h; omega⟩
    have hRest := ih (offset + 1) (by simp only [List.length_cons] at h; omega)
      (fun a ha => hn a (List.mem_cons_of_mem _ ha))
    have hOne := nodup_of_map ((hn c List.mem_cons_self).sublist (emitOne_points P id c.chosen.edges))
    change ((emitOne P id rest.out c.chosen.edges).out).Nodup
    rw [emitOne_append]
    refine List.nodup_append.mpr ⟨hOne, hRest, ?_⟩
    intro a ha b hb he
    subst b
    obtain ⟨hId, _⟩ := (by simpa only [List.not_mem_nil, false_or] using
      (emitOne_mem P id [] c.chosen.edges a).mp ha : a.occurrence = id ∧ TurnInterval P c.chosen.edges a)
    obtain ⟨j, _, he, _⟩ := (emitRows_spec P (offset + 1) cs _ a).mp hb
    have hZero : a.occurrence.val = offset := congrArg Fin.val hId
    omega

private theorem adjacent_vertices {a b : Fin n} {pre post : List (Edge n)} {e f : Edge n}
    (h : Scan.Path a b (pre ++ e :: f :: post)) : e.2 = f.1 := by
  obtain ⟨start, _, hTail⟩ := Scan.Path.append_iff.mp h
  have hs : Scan.Path start b ([e, f] ++ post) := hTail
  obtain ⟨last, hPair, _⟩ := Scan.Path.append_iff.mp hs
  have hFirst := (Scan.Path.snoc_iff.mp (show Scan.Path start last ([e] ++ [f]) from hPair)).2
  exact (Scan.Path.snoc_iff.mp (show Scan.Path start f.1 ([] ++ [e]) from hFirst)).1.symm

theorem poolIntervals_covers (P : Input n) (pool : List (RoundChoice n))
    (hPaths : ∀ i : Id pool.length, ∃ a b, Scan.Path a b pool[i.val].chosen.edges) (mark : Mark n)
    (i : Id pool.length) : i ∈ covers (poolIntervals P pool).out mark ↔ i ∈ StartWindows.occurrenceHits P pool mark := by
  rw [mem_covers, StartWindows.mem_occurrenceHits]
  constructor
  · rintro ⟨a, ha, rfl, hPoint, hLow, hHigh⟩
    obtain ⟨pre, e, f, post, he, hp, hlo, hhi⟩ := (poolIntervals_mem P pool a).mp ha
    obtain ⟨start, last, hPath⟩ := hPaths a.occurrence
    have hMatches := adjacent_vertices (he ▸ hPath)
    refine ⟨pre.length + 1, pre, e, f, post, he, rfl, hp.symm.trans hPoint, hMatches.symm.trans (hp.symm.trans hPoint), ?_, ?_⟩
    · simpa [key, hlo] using hLow
    · simpa [key, hhi] using hHigh
  · rintro ⟨_, pre, e, f, post, he, _, hp, _, hLow, hHigh⟩
    let a : Interval pool.length n := ⟨i, e.2, edgeSlope P e, edgeSlope P f⟩
    exact ⟨a, (poolIntervals_mem P pool a).mpr ⟨pre, e, f, post, he, rfl, rfl, rfl⟩, rfl, hp,
      by simpa [a, key] using hLow, by simpa [a, key] using hHigh⟩

theorem poolIntervals_wellFormed (P : Input n) (pool : List (RoundChoice n))
    (hChains : ∀ i : Id pool.length, ∃ a b, ChainReplacement.Increasing P a b pool[i.val].chosen.edges) :
    WellFormed (poolIntervals P pool).out ∧
      ∀ a ∈ (poolIntervals P pool).out, a.low ∈ CrossingBound.pairSlopes P ∧ a.high ∈ CrossingBound.pairSlopes P := by
  have hNodup (i : Id pool.length) : (pool[i.val].chosen.edges.map Prod.snd).Nodup := by
    obtain ⟨a, b, h⟩ := hChains i
    exact h.vertex_order.nodup.of_cons
  have hEach : ∀ a ∈ (poolIntervals P pool).out,
      a.low < a.high ∧ a.low ∈ CrossingBound.pairSlopes P ∧ a.high ∈ CrossingBound.pairSlopes P := by
    intro a ha
    obtain ⟨pre, e, f, post, he, _, hlo, hhi⟩ := (poolIntervals_mem P pool a).mp ha
    obtain ⟨_, _, h⟩ := hChains a.occurrence
    have hOrd := h.ordered
    rw [he] at hOrd
    have hTurn := (List.pairwise_cons.mp (List.pairwise_append.mp hOrd).2.1).1 f (by simp)
    have hE := h.rightward e (by simp [he])
    have hF := h.rightward f (by simp [he])
    have hS1 := CrossingBound.edgeSlope_mem_pairSlopes (P := P) (e := e)
      (fun he => hE.ne (congrArg (fun z => (P.pt z).1) he))
    have hS2 := CrossingBound.edgeSlope_mem_pairSlopes (P := P) (e := f)
      (fun he => hF.ne (congrArg (fun z => (P.pt z).1) he))
    exact ⟨by simpa only [hlo, hhi] using ChainReplacement.key_lt_key.mp hTurn, by rwa [hlo], by rwa [hhi]⟩
  refine ⟨⟨fun a ha => (hEach a ha).1, ?_, ?_⟩, fun a ha => (hEach a ha).2⟩
  · intro a ha b hb hOwner hPoint
    have hA := (poolIntervals_mem P pool a).mp ha
    have hB := (poolIntervals_mem P pool b).mp hb
    let es := pool[b.occurrence.val].chosen.edges
    have hA' : a ∈ (emitOne P b.occurrence [] es).out :=
      (emitOne_mem P b.occurrence [] es a).mpr (Or.inr ⟨hOwner, by simpa only [es, ← hOwner] using hA⟩)
    have hB' : b ∈ (emitOne P b.occurrence [] es).out := (emitOne_mem P b.occurrence [] es b).mpr (Or.inr ⟨rfl, hB⟩)
    exact eq_of_same_map ((hNodup b.occurrence).sublist (emitOne_points P b.occurrence es)) hA' hB' hPoint
  · apply emitRows_nodup
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    exact hNodup ⟨j, hj⟩

def fastWindowSelector (P : Input n) (sorted : Array ℝ) : StartWindows.WindowSelector n :=
  fun _ _ pool =>
    let intervals := poolIntervals P pool
    let selected := fastSelect sorted intervals.out
    ⟨selected.out, intervals.steps + selected.steps + 8⟩

theorem fastWindowSelector_charge_output (P : Input n) (sorted : Array ℝ) (width t : Nat)
    (pool : List (RoundChoice n)) :
    12 * (fastWindowSelector P sorted width t pool).out.length ≤ (fastWindowSelector P sorted width t pool).steps := by
  let intervals := poolIntervals P pool
  let plan := buildAgenda sorted intervals.out
  let pass := IntervalPass.selectIntervals plan.out
  have h := IntervalPass.selectIntervals_charge_output plan.out
  change 12 * pass.out.length ≤ intervals.steps + (plan.steps + pass.steps + 12) + 8
  change 12 * pass.out.length ≤ pass.steps at h
  omega

theorem fastWindowSelector_length_le {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (current : List (Mark n)) :
    let pool := (StartWindows.roundPool P width t hWidth current).out
    (fastWindowSelector P (RayRank.sortedMarks (CrossingBound.pairSlopes P)) width t pool).out.length ≤ pool.length := by
  let pool := (StartWindows.roundPool P width t hWidth current).out
  let F := StartWindows.roundFamily hx width t hWidth current
  have hChains (i : Id pool.length) : ∃ a b, ChainReplacement.Increasing P a b pool[i.val].chosen.edges :=
    ⟨F.first i, F.last i, F.increasing i⟩
  obtain ⟨hWell, hSlopes⟩ := poolIntervals_wellFormed P pool hChains
  exact IntervalPass.selectIntervals_length_le (buildAgenda_valid hWell (CrossingBound.pairSlopes P) hSlopes)

theorem fastWindowSelector_window {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (hT : 3 ≤ t) (current : List (Mark n)) (anchor : Mark n)
    (hBlock : ∀ mark ∈ current, StartWindows.block width mark = StartWindows.block width anchor) {cap : Nat}
    (hCap : 5832 * CrossingBound.phi (2 * width : Nat) t ≤ (cap : ℝ)) :
    let pool := (StartWindows.roundPool P width t hWidth current).out
    let I := (poolIntervals P pool).out
    let E := 2 * I.length
    let selected := fastWindowSelector P (RayRank.sortedMarks (CrossingBound.pairSlopes P)) width t pool
    (∀ mark ∈ selected.out, CrossingBound.GapMidpoint (CrossingBound.pairSlopes P) mark.slope) ∧
    (∀ c ∈ pool, ∃ mark ∈ selected.out, StartWindows.HitsInternal P mark c.chosen.edges) ∧
    selected.out.length ≤ 2 * cap * (pool.length.log2 + 1) ∧ E ≤ 2 * (t * pool.length) ∧
    selected.steps ≤ (120 * (E.log2 + 2)) * max 1 E +
       (24 * ((CrossingBound.pairSlopes P).card.log2 + 1) + 108) * E + (80 * E + 36) * (pool.length.log2 + 1) +
       (28 * t + 80) * pool.length + 84 := by
  let pool := (StartWindows.roundPool P width t hWidth current).out
  let F := StartWindows.roundFamily hx width t hWidth current
  let intervals := poolIntervals P pool
  let S := CrossingBound.pairSlopes P
  have hChains (i : Id pool.length) : ∃ a b, ChainReplacement.Increasing P a b pool[i.val].chosen.edges :=
    ⟨F.first i, F.last i, F.increasing i⟩
  have hPaths (i : Id pool.length) : ∃ a b, Scan.Path a b pool[i.val].chosen.edges := ⟨F.first i, F.last i, (F.increasing i).path⟩
  obtain ⟨hWell, hSlopes⟩ := poolIntervals_wellFormed P pool hChains
  have hSame (mark : Mark n) : covers intervals.out mark = StartWindows.occurrenceHits P pool mark := by
    ext id
    exact poolIntervals_covers P pool hPaths mark id
  have hPack : HittingPasses.Packing (covers intervals.out) (StartWindows.globalMarks P) Finset.univ cap := by
    rw [funext hSame]
    exact StartWindows.roundPool_packing hx width t hWidth hT current anchor hBlock hCap
  obtain ⟨hMarks, hCover, _⟩ := StartWindows.window_reference_selection hx width t hWidth hT current anchor hBlock hCap
  have hHit (id : Id pool.length) : ∃ mark ∈ StartWindows.globalMarks P, id ∈ covers intervals.out mark := by
    obtain ⟨mark, hm, hh⟩ := hCover pool[id.val] (List.getElem_mem id.isLt)
    refine ⟨mark, (StartWindows.globalMarks_mem P mark).mpr (hMarks mark hm), ?_⟩
    rw [hSame]
    exact (StartWindows.mem_occurrenceHits P pool mark id).mpr hh
  obtain ⟨hValid, hSelected, hSize, hPrice⟩ := fastSelect_verified hWell S hSlopes hPack hHit
  have hLen (c : RoundChoice n) (hc : c ∈ pool) : c.chosen.edges.length ≤ t :=
    (StartWindows.roundPool_sound hx width t hWidth current hc).2.1.le
  obtain ⟨hIntLen, hIntCost⟩ := poolIntervals_cost P t pool hLen
  refine ⟨hValid, ?_, hSize, Nat.mul_le_mul_left 2 hIntLen, ?_⟩
  · intro c hc
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hc
    let id : Id pool.length := ⟨j, hj⟩
    obtain ⟨mark, hm, hi⟩ := hSelected id
    rw [hSame] at hi
    have hh := (StartWindows.mem_occurrenceHits P pool mark id).mp hi
    change StartWindows.HitsInternal P mark pool[j].chosen.edges at hh
    rw [he] at hh
    exact ⟨mark, hm, hh⟩
  · change intervals.steps + (fastSelect (RayRank.sortedMarks S) intervals.out).steps + 8 ≤ _
    have hSum := Nat.add_le_add_right (Nat.add_le_add hIntCost hPrice) 8
    convert hSum using 1
    ring

theorem fastWindowSelector_covers (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) :
    StartWindows.SelectorCovers P (fastWindowSelector P (RayRank.sortedMarks (CrossingBound.pairSlopes P))) := by
  intro width t hT hWidth group hSorted
  dsimp only
  intro c hc
  cases group with
  | nil => simp [StartWindows.roundPool] at hc
  | cons anchor rest =>
    have hBlock : ∀ mark ∈ anchor :: rest, StartWindows.block width mark = StartWindows.block width anchor := by
      intro mark hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exact ((List.pairwise_cons.mp hSorted).1 mark hm).symm
    obtain ⟨cap, hCap⟩ := exists_nat_ge (5832 * CrossingBound.phi (2 * width : Nat) t)
    exact (fastWindowSelector_window hx width t hWidth (by omega) (anchor :: rest) anchor hBlock hCap).2.1 c hc

end ConvexLean.IntervalEndpoints

namespace ConvexLean.IntervalEndpoints

open Cost (Counted)
open ChainReplacement (Edge)
open Directions (edgeSlope)
open IntervalActive (Id)
open StartWindows (RoundChoice)

variable {m n : Nat}

/-- Remember the directed edges that give each endpoint of a turn interval. -/
structure IndexedInterval (m n : Nat) where
  occurrence : Id m
  point : Fin n
  low : Edge n
  high : Edge n

def IndexedInterval.decode (P : Input n) (a : IndexedInterval m n) : Interval m n :=
  ⟨a.occurrence, a.point, edgeSlope P a.low, edgeSlope P a.high⟩

private def emitIndexedOne (id : Id m) (tail : List (IndexedInterval m n)) :
    List (Edge n) → Counted (List (IndexedInterval m n))
  | e :: f :: rest =>
    let more := emitIndexedOne id tail (f :: rest)
    ⟨⟨id, e.2, e, f⟩ :: more.out, more.steps + 28⟩
  | _ => ⟨tail, 4⟩

private theorem emitIndexedOne_ref (P : Input n) (id : Id m) (tail : List (IndexedInterval m n)) (es : List (Edge n)) :
    (emitIndexedOne id tail es).out.map (IndexedInterval.decode P) =
        (emitOne P id (tail.map (IndexedInterval.decode P)) es).out ∧
      (emitIndexedOne id tail es).steps = (emitOne P id (tail.map (IndexedInterval.decode P)) es).steps := by
  induction es with
  | nil => exact ⟨rfl, rfl⟩
  | cons e rest ih =>
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest => simp only [emitIndexedOne, emitOne, List.map_cons, IndexedInterval.decode, ih.1, ih.2, true_and]

private def emitIndexedRows (offset : Nat) (rows : List (RoundChoice n)) (h : offset + rows.length ≤ m) :
    Counted (List (IndexedInterval m n)) :=
  match rows with
  | [] => ⟨[], 4⟩
  | c :: cs =>
    let id : Id m := ⟨offset, by simp only [List.length_cons] at h; omega⟩
    let rest := emitIndexedRows (offset + 1) cs (by simp only [List.length_cons] at h; omega)
    let row := emitIndexedOne id rest.out c.chosen.edges
    ⟨row.out, rest.steps + row.steps + 16⟩

private theorem emitIndexedRows_ref (P : Input n) (offset : Nat) (rows : List (RoundChoice n))
    (h : offset + rows.length ≤ m) :
    (emitIndexedRows offset rows h).out.map (IndexedInterval.decode P) = (emitRows P offset rows h).out ∧
      (emitIndexedRows offset rows h).steps = (emitRows P offset rows h).steps := by
  induction rows generalizing offset with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    let id : Id m := ⟨offset, by simp only [List.length_cons] at h; omega⟩
    let rest := emitIndexedRows (m := m) (offset + 1) cs (by simp only [List.length_cons] at h; omega)
    let ref := emitRows (m := m) P (offset + 1) cs (by simp only [List.length_cons] at h; omega)
    have hTail : rest.out.map (IndexedInterval.decode P) = ref.out ∧ rest.steps = ref.steps := ih _ _
    obtain ⟨hRow, hCost⟩ := emitIndexedOne_ref P id rest.out c.chosen.edges
    rw [hTail.1] at hRow hCost
    change (emitIndexedOne id rest.out c.chosen.edges).out.map (IndexedInterval.decode P) =
        (emitOne P id ref.out c.chosen.edges).out ∧
      rest.steps + (emitIndexedOne id rest.out c.chosen.edges).steps + 16 =
        ref.steps + (emitOne P id ref.out c.chosen.edges).steps + 16
    exact ⟨hRow, by rw [hTail.2, hCost]⟩

def indexedPool (pool : List (RoundChoice n)) : Counted (List (IndexedInterval pool.length n)) :=
  let run := emitIndexedRows 0 pool (by simp)
  ⟨run.out, run.steps + 8 * pool.length + 4⟩

theorem indexedPool_ref (P : Input n) (pool : List (RoundChoice n)) :
    (indexedPool pool).out.map (IndexedInterval.decode P) = (poolIntervals P pool).out ∧
      (indexedPool pool).steps = (poolIntervals P pool).steps := by
  obtain ⟨hOut, hStep⟩ := emitIndexedRows_ref P 0 pool (Nat.zero_add pool.length).le
  exact ⟨hOut, by simp only [indexedPool, poolIntervals, hStep]⟩

end ConvexLean.IntervalEndpoints
