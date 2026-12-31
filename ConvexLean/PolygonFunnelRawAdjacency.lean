import ConvexLean.PolygonFunnelDualPlan

/-! Sort the geometric edge incidences of a triangulation and extract its
unoriented dual links. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open scoped List
open Cost (Counted)

noncomputable section

variable {n faces : ℕ}

/-- One cyclic edge occurrence of a raw triangular face. -/
structure EdgeOccurrence (n faces : ℕ) where
  entry : Entry faces
  first : Fin n
  second : Fin n

/-- A constant-time key for the undirected pair of endpoint indices. -/
def EdgeOccurrence.key (e : EdgeOccurrence n faces) : ℕ :=
  (min e.first.val e.second.val)*n + max e.first.val e.second.val

private theorem endpoint_key_injective {a b c d : Fin n}
    (h : min a.val b.val*n + max a.val b.val = min c.val d.val*n + max c.val d.val) :
    ((a,b) = (c,d) ∨ (a,b) = (d,c)) := by
  have hAB : max a.val b.val < n := max_lt a.isLt b.isLt
  have hCD : max c.val d.val < n := max_lt c.isLt d.isLt
  have hMod (lo hi : ℕ) : (lo*n+hi)%n = hi%n := by
    rw [Nat.add_comm (lo*n),Nat.mul_comm lo n,Nat.add_mul_mod_self_left]
  have hUpper := congrArg (· % n) h
  have hHi : max a.val b.val = max c.val d.val := by
    simpa only [hMod,Nat.mod_eq_of_lt hAB,Nat.mod_eq_of_lt hCD] using hUpper
  have hLo : min a.val b.val = min c.val d.val := by
    rw [hHi] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt a.isLt) (Nat.add_right_cancel h)
  rcases le_total a.val b.val with hab | hba <;> rcases le_total c.val d.val with hcd | hdc
  · rw [min_eq_left hab,min_eq_left hcd] at hLo
    rw [max_eq_right hab,max_eq_right hcd] at hHi
    exact Or.inl (Prod.ext (Fin.ext hLo) (Fin.ext hHi))
  · rw [min_eq_left hab,min_eq_right hdc] at hLo
    rw [max_eq_right hab,max_eq_left hdc] at hHi
    exact Or.inr (Prod.ext (Fin.ext hLo) (Fin.ext hHi))
  · rw [min_eq_right hba,min_eq_left hcd] at hLo
    rw [max_eq_left hba,max_eq_right hcd] at hHi
    exact Or.inr (Prod.ext (Fin.ext hHi) (Fin.ext hLo))
  · rw [min_eq_right hba,min_eq_right hdc] at hLo
    rw [max_eq_left hba,max_eq_left hdc] at hHi
    exact Or.inl (Prod.ext (Fin.ext hHi) (Fin.ext hLo))

theorem EdgeOccurrence.key_eq_iff (e f : EdgeOccurrence n faces) :
    e.key = f.key ↔
      (e.first,e.second) = (f.first,f.second) ∨ (e.first,e.second) = (f.second,f.first) := by
  constructor
  · exact endpoint_key_injective
  · rintro (h | h)
    · have hf : e.first = f.first := congrArg Prod.fst h
      have hs : e.second = f.second := congrArg Prod.snd h
      simp [EdgeOccurrence.key,hf,hs]
    · have hf : e.first = f.second := congrArg Prod.fst h
      have hs : e.second = f.first := congrArg Prod.snd h
      simp [EdgeOccurrence.key,hf,hs,min_comm,max_comm]

private def edgeLE (e f : EdgeOccurrence n faces) : Bool := decide (e.key ≤ f.key)

/-- Consecutive equal signatures in a sorted incidence list are dual links. -/
def scanEdgeLinks : List (EdgeOccurrence n faces) →
    Counted (List (EdgeOccurrence n faces × EdgeOccurrence n faces))
  | [] => ⟨[],8⟩
  | a :: rest =>
    match rest with
    | [] => ⟨[],8⟩
    | b :: _ =>
      let tail := scanEdgeLinks rest
      ⟨if a.key = b.key then (a,b) :: tail.out else tail.out,tail.steps+24⟩

theorem scanEdgeLinks_steps (xs : List (EdgeOccurrence n faces)) :
    (scanEdgeLinks xs).steps ≤ 24*xs.length+8 := by
  induction xs with
  | nil => simp [scanEdgeLinks]
  | cons a rest ih =>
    cases rest with
    | nil => simp [scanEdgeLinks]
    | cons b tail =>
      change (scanEdgeLinks (b :: tail)).steps+24 ≤ 24*(a :: b :: tail).length+8
      simp only [List.length_cons] at ih ⊢
      omega

theorem mem_scanEdgeLinks (xs : List (EdgeOccurrence n faces)) (e f : EdgeOccurrence n faces) :
    (e,f) ∈ (scanEdgeLinks xs).out ↔ e.key = f.key ∧ [e,f] <:+: xs := by
  induction xs with
  | nil => simp [scanEdgeLinks]
  | cons a rest ih =>
    cases rest with
    | nil =>
      have hNo : ¬ [e,f] <:+: [a] := by intro h; have := h.length_le; simp at this
      simp [scanEdgeLinks,hNo]
    | cons b tail =>
      rw [List.infix_cons_iff]
      change (e,f) ∈ (if a.key = b.key then (a,b) :: (scanEdgeLinks (b :: tail)).out
        else (scanEdgeLinks (b :: tail)).out) ↔ _
      by_cases hEq : a.key = b.key
      · rw [if_pos hEq,List.mem_cons]
        constructor
        · rintro (h | h)
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
            exact ⟨hEq,Or.inl (List.prefix_append _ _)⟩
          · exact (ih.mp h).imp_right Or.inr
        · rintro ⟨hCode,h | h⟩
          · obtain ⟨he,hOne⟩ := List.cons_prefix_cons.mp h
            obtain ⟨hf,_⟩ := List.cons_prefix_cons.mp hOne
            exact Or.inl (Prod.ext he hf)
          · exact Or.inr (ih.mpr ⟨hCode,h⟩)
      · rw [if_neg hEq,ih]
        constructor
        · exact fun h => h.imp_right Or.inr
        · rintro ⟨hCode,h | h⟩
          · obtain ⟨he,hOne⟩ := List.cons_prefix_cons.mp h
            obtain ⟨hf,_⟩ := List.cons_prefix_cons.mp hOne
            exact (hEq ((congrArg EdgeOccurrence.key he).symm.trans
              (hCode.trans (congrArg EdgeOccurrence.key hf)))).elim
          · exact ⟨hCode,h⟩

private theorem first_two_equal_keys_adjacent {x y : EdgeOccurrence n faces}
    {xs : List (EdgeOccurrence n faces)} (hSorted : (x :: xs).Pairwise fun a b => a.key ≤ b.key)
    (hDistinct : (x :: xs).Nodup) (hy : y ∈ xs) (hEq : x.key = y.key)
    (hOnly : ∀ z ∈ x :: xs, z.key = x.key → z = x ∨ z = y) :
    [x,y] <:+: x :: xs := by
  cases xs with
  | nil => simp at hy
  | cons z zs =>
    rcases List.mem_cons.mp hy with h | h
    · subst z
      exact List.infix_append_left
    · have hLow := (List.pairwise_cons.mp hSorted).1 z List.mem_cons_self
      have hHigh := (List.pairwise_cons.mp (List.pairwise_cons.mp hSorted).2).1 y h
      have hKey : z.key = x.key := le_antisymm (hHigh.trans hEq.ge) hLow
      rcases hOnly z (by simp) hKey with hx | hy
      · exact False.elim ((List.nodup_cons.mp hDistinct).1 (hx ▸ List.mem_cons_self))
      · subst z
        exact List.infix_append_left

/-- With distinct occurrences and at most two incidences on an edge, both
occurrences are consecutive after sorting. -/
theorem equal_occurrences_adjacent {e f : EdgeOccurrence n faces} (hNe : e ≠ f)
    {xs : List (EdgeOccurrence n faces)} (hSorted : xs.Pairwise fun a b => a.key ≤ b.key)
    (hDistinct : xs.Nodup) (he : e ∈ xs) (hf : f ∈ xs) (hEq : e.key = f.key)
    (hOnly : ∀ x ∈ xs, x.key = e.key → x = e ∨ x = f) :
    [e,f] <:+: xs ∨ [f,e] <:+: xs := by
  induction xs with
  | nil => simp at he
  | cons x xs ih =>
    by_cases hE : x = e
    · subst x
      exact Or.inl (first_two_equal_keys_adjacent hSorted hDistinct
        ((List.mem_cons.mp hf).resolve_left hNe.symm) hEq hOnly)
    by_cases hF : x = f
    · subst x
      have hOnly' : ∀ y ∈ f :: xs, y.key = f.key → y = f ∨ y = e :=
        fun y hy h => (hOnly y hy (h.trans hEq.symm)).symm
      exact Or.inr (first_two_equal_keys_adjacent hSorted hDistinct
        ((List.mem_cons.mp he).resolve_left hNe) hEq.symm hOnly')
    have hTail : xs <:+: x :: xs := by
      have h : xs <:+: [x] ++ xs := List.infix_append_right
      exact h
    exact (ih (List.pairwise_cons.mp hSorted).2 (List.nodup_cons.mp hDistinct).2
      ((List.mem_cons.mp he).resolve_left (Ne.symm hE))
      ((List.mem_cons.mp hf).resolve_left (Ne.symm hF))
      (fun y hy h => hOnly y (List.mem_cons_of_mem x hy) h)).imp
        (fun h => h.trans hTail) (fun h => h.trans hTail)

/-- Sort the raw edge records and emit the links by a single sequential scan. -/
def dualLinks (xs : List (EdgeOccurrence n faces)) :
    Counted (List (EdgeOccurrence n faces × EdgeOccurrence n faces)) :=
  let ordered := Cost.sort edgeLE 14 xs
  let links := scanEdgeLinks ordered.out
  ⟨links.out,ordered.steps+links.steps+8⟩

/-- A dual link is reported once in one of its two directions. Completeness
uses the conforming-mesh condition that the common edge has only two incidents. -/
theorem dualLinks_pair_complete {xs : List (EdgeOccurrence n faces)} (hNodup : xs.Nodup)
    {e f : EdgeOccurrence n faces} (he : e ∈ xs) (hf : f ∈ xs) (hNe : e ≠ f)
    (hSame : e.key = f.key) (hOnly : ∀ x ∈ xs, x.key = e.key → x = e ∨ x = f) :
    (e,f) ∈ (dualLinks xs).out ∨ (f,e) ∈ (dualLinks xs).out := by
  let sorted := (Cost.sort edgeLE 14 xs).out
  have hPerm : sorted.Perm xs := Cost.sort_perm _ _ _
  have hSorted : sorted.Pairwise fun a b => a.key ≤ b.key := by
    have hTrans (a b c : EdgeOccurrence n faces) : edgeLE a b → edgeLE b c → edgeLE a c :=
      fun hab hbc => decide_eq_true_eq.mpr ((decide_eq_true_eq.mp hab).trans (decide_eq_true_eq.mp hbc))
    have hTotal (a b : EdgeOccurrence n faces) : edgeLE a b || edgeLE b a := by
      simpa only [edgeLE,Bool.or_eq_true,decide_eq_true_eq] using le_total a.key b.key
    exact (Cost.sort_pairwise edgeLE 14 xs hTrans hTotal).imp (fun h => decide_eq_true_eq.mp h)
  have hAdjacent := equal_occurrences_adjacent hNe hSorted (hPerm.nodup_iff.mpr hNodup)
    (hPerm.mem_iff.mpr he) (hPerm.mem_iff.mpr hf) hSame (fun x hx h => hOnly x (hPerm.mem_iff.mp hx) h)
  exact hAdjacent.imp (fun h => (mem_scanEdgeLinks sorted e f).mpr ⟨hSame,h⟩)
    (fun h => (mem_scanEdgeLinks sorted f e).mpr ⟨hSame.symm,h⟩)

/-- Every reported link names two input occurrences with equal undirected keys. -/
theorem dualLinks_pair_sound {xs : List (EdgeOccurrence n faces)} {e f : EdgeOccurrence n faces}
    (h : (e,f) ∈ (dualLinks xs).out) : e ∈ xs ∧ f ∈ xs ∧ e.key = f.key := by
  let sorted := (Cost.sort edgeLE 14 xs).out
  have hPerm : sorted.Perm xs := Cost.sort_perm _ _ _
  have ⟨hEq,hPair⟩ := (mem_scanEdgeLinks sorted e f).mp h
  exact ⟨hPerm.mem_iff.mp (hPair.subset (by simp)),hPerm.mem_iff.mp (hPair.subset (by simp)),hEq⟩

/-- The absolute cost includes sorting and scanning the raw edge records. -/
theorem dualLinks_steps (xs : List (EdgeOccurrence n faces)) :
    (dualLinks xs).steps ≤ (Cost.sort edgeLE 14 xs).steps+24*xs.length+16 := by
  have hLen := (Cost.sort_perm edgeLE 14 xs).length_eq
  have hScan := scanEdgeLinks_steps (Cost.sort edgeLE 14 xs).out
  rw [hLen] at hScan
  unfold dualLinks
  dsimp
  omega

theorem scanEdgeLinks_length_le (xs : List (EdgeOccurrence n faces)) :
    (scanEdgeLinks xs).out.length ≤ xs.length := by
  induction xs with
  | nil => simp [scanEdgeLinks]
  | cons a rest ih =>
    cases rest with
    | nil => simp [scanEdgeLinks]
    | cons b tail =>
      change (if a.key = b.key then (a,b) :: (scanEdgeLinks (b :: tail)).out
        else (scanEdgeLinks (b :: tail)).out).length ≤ (a :: b :: tail).length
      split <;> simp only [List.length_cons] at ih ⊢ <;> omega

theorem dualLinks_length_le (xs : List (EdgeOccurrence n faces)) : (dualLinks xs).out.length ≤ xs.length :=
  (scanEdgeLinks_length_le (Cost.sort edgeLE 14 xs).out).trans (Cost.sort_perm edgeLE 14 xs).length_eq.le

theorem dualLinks_pair_distinct {xs : List (EdgeOccurrence n faces)} (hNodup : xs.Nodup)
    {e f : EdgeOccurrence n faces} (h : (e,f) ∈ (dualLinks xs).out) : e ≠ f := by
  let sorted := (Cost.sort edgeLE 14 xs).out
  have hPerm : sorted.Perm xs := Cost.sort_perm _ _ _
  have hPair := (mem_scanEdgeLinks sorted e f).mp h
  have hSimple := (hPerm.nodup_iff.mpr hNodup).sublist hPair.2.sublist
  intro hEq
  subst f
  exact (List.nodup_cons.mp hSimple).1 List.mem_cons_self

theorem dualLinks_steps_log (xs : List (EdgeOccurrence n faces)) :
    (dualLinks xs).steps ≤ 110*(xs.length.log2+2)*max 1 xs.length+24*xs.length+16 := by
  have hSort := Cost.sort_steps_log edgeLE 14 xs
  have hTotal := dualLinks_steps xs
  norm_num only at hSort
  omega

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
