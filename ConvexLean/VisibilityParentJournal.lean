import ConvexLean.PolygonFanPrepare

/-! Replay sparse shortest-path parent changes in dense arrays. A stamped log in each
parent bucket allows constant-time edits and ignores retired assignments on the scan. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Stamp (n : ℕ) := Fin n × ℕ
abbrev ParentMap (n : ℕ) := Fin n → Option (Fin n)

structure Change (n : ℕ) where
  child : Fin n
  parent : Option (Fin n)
  deriving DecidableEq

structure Journal (n : ℕ) where
  clock : ℕ
  current : Vector (Option (Stamp n)) n
  buckets : Vector (List (Stamp n)) n

def empty (n : ℕ) : Journal n := ⟨0,Vector.replicate n none,Vector.replicate n []⟩

def Journal.read (J : Journal n) : ParentMap n := fun v => (J.current.get v).map Prod.fst

def changeMap (f : ParentMap n) (c : Change n) : ParentMap n :=
  fun v => if v = c.child then c.parent else f v

def Journal.patch (J : Journal n) (c : Change n) : Journal n :=
  let now := J.current.set c.child.val (c.parent.map fun p => (p,J.clock)) c.child.isLt
  let bs := match c.parent with
    | none => J.buckets
    | some p => J.buckets.set p.val ((c.child,J.clock) :: J.buckets.get p) p.isLt
  ⟨J.clock+1,now,bs⟩

theorem patch_current (J : Journal n) (c : Change n) (v : Fin n) :
    (J.patch c).current.get v =
      if v = c.child then c.parent.map (fun p => (p,J.clock)) else J.current.get v := by
  by_cases h : v = c.child
  · subst v
    rw [if_pos rfl]
    change (J.current.set c.child.val (c.parent.map fun p => (p,J.clock)) c.child.isLt)[c.child.val] = _
    rw [Vector.getElem_set_self]
  · have hv : c.child.val ≠ v.val := fun he => h (Fin.ext he.symm)
    rw [if_neg h]
    change (J.current.set c.child.val (c.parent.map fun p => (p,J.clock)) c.child.isLt)[v.val] =
      J.current[v.val]
    rw [Vector.getElem_set_ne _ _ hv]

theorem patch_buckets (J : Journal n) (c : Change n) (p : Fin n) :
    (J.patch c).buckets.get p =
      if c.parent = some p then (c.child,J.clock) :: J.buckets.get p else J.buckets.get p := by
  cases he : c.parent with
  | none => simp [Journal.patch,he]
  | some q =>
    by_cases h : p = q
    · subst p
      simp only [Journal.patch,he,ite_true]
      change (J.buckets.set q.val ((c.child,J.clock) :: J.buckets.get q) q.isLt)[q.val] = _
      rw [Vector.getElem_set_self]
    · have hv : q.val ≠ p.val := fun he => h (Fin.ext he.symm)
      simp only [Journal.patch,he,Option.some.injEq,if_neg (Ne.symm h)]
      change (J.buckets.set q.val ((c.child,J.clock) :: J.buckets.get q) q.isLt)[p.val] =
        J.buckets[p.val]
      rw [Vector.getElem_set_ne _ _ hv]

theorem patch_read (J : Journal n) (c : Change n) : (J.patch c).read = changeMap J.read c := by
  funext v
  simp only [Journal.read,changeMap,patch_current]
  split
  · cases c.parent <;> rfl
  · rfl

structure Journal.Valid (J : Journal n) : Prop where
  bucketNodup : ∀ p, (J.buckets.get p).Nodup
  oldStamps : ∀ p e, e ∈ J.buckets.get p → e.2 < J.clock
  present : ∀ v p k, J.current.get v = some (p,k) → (v,k) ∈ J.buckets.get p

theorem empty_valid (n : ℕ) : (empty n).Valid := by
  constructor <;> simp [empty,Vector.get]

theorem patch_valid {J : Journal n} (h : J.Valid) (c : Change n) : (J.patch c).Valid := by
  constructor
  · intro p
    rw [patch_buckets]
    split
    · exact List.nodup_cons.mpr ⟨fun he => (Nat.lt_irrefl _ (h.oldStamps p _ he)),h.bucketNodup p⟩
    · exact h.bucketNodup p
  · intro p e he
    rw [patch_buckets] at he
    change e.2 < J.clock+1
    split at he
    · rcases List.mem_cons.mp he with rfl | he
      · exact Nat.lt_succ_self _
      · exact (h.oldStamps p e he).trans (Nat.lt_succ_self _)
    · exact (h.oldStamps p e he).trans (Nat.lt_succ_self _)
  · intro v p k hv
    rw [patch_current] at hv
    rw [patch_buckets]
    by_cases he : v = c.child
    · subst v
      rw [if_pos rfl] at hv
      cases hc : c.parent with
      | none => simp [hc] at hv
      | some q =>
        have hEq : (q,J.clock) = (p,k) := Option.some.inj (by simpa only [hc,Option.map_some] using hv)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hEq
        simp [hc]
    · rw [if_neg he] at hv
      have hMem := h.present v p k hv
      split
      · exact List.mem_cons_of_mem _ hMem
      · exact hMem

def applyChanges (J : Journal n) : List (Change n) → Counted (Journal n)
  | [] => ⟨J,4⟩
  | c :: cs =>
    let r := applyChanges (J.patch c) cs
    ⟨r.out,r.steps+24⟩

def expected (f : ParentMap n) : List (Change n) → ParentMap n
  | [] => f
  | c :: cs => expected (changeMap f c) cs

theorem applyChanges_read (J : Journal n) (changes : List (Change n)) :
    (applyChanges J changes).out.read = expected J.read changes := by
  induction changes generalizing J with
  | nil => rfl
  | cons c cs ih =>
    simp only [applyChanges,expected]
    rw [ih,patch_read]

theorem applyChanges_valid {J : Journal n} (h : J.Valid) (changes : List (Change n)) :
    (applyChanges J changes).out.Valid := by
  induction changes generalizing J with
  | nil => exact h
  | cons c cs ih => exact ih (patch_valid h c)

theorem applyChanges_steps (J : Journal n) (changes : List (Change n)) :
    (applyChanges J changes).steps = 24*changes.length+4 := by
  induction changes generalizing J with
  | nil => rfl
  | cons c cs ih =>
    simp only [applyChanges,List.length_cons,ih]
    omega

theorem applyChanges_clock (J : Journal n) (changes : List (Change n)) :
    (applyChanges J changes).out.clock = J.clock+changes.length := by
  induction changes generalizing J with
  | nil => simp [applyChanges]
  | cons c cs ih =>
    simp only [applyChanges,List.length_cons,ih,Journal.patch]
    omega

def Journal.mass (J : Journal n) (roots : List (Fin n)) : ℕ :=
  (roots.map fun p => (J.buckets.get p).length).sum

theorem patch_mass (J : Journal n) (c : Change n) (roots : List (Fin n)) (h : roots.Nodup) :
    (J.patch c).mass roots ≤ J.mass roots+1 := by
  induction roots with
  | nil => simp [Journal.mass]
  | cons p ps ih =>
    have hTail := ih (List.nodup_cons.mp h).2
    simp only [Journal.mass,List.map_cons,List.sum_cons] at ⊢
    rw [patch_buckets]
    split
    · rename_i hc
      have hOff (q : Fin n) (hq : q ∈ ps) : c.parent ≠ some q := by
        rw [hc]
        exact fun he => (List.nodup_cons.mp h).1 ((Option.some.inj he).symm ▸ hq)
      have he : (J.patch c).mass ps = J.mass ps := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro q hq
        rw [patch_buckets,if_neg (hOff q hq)]
      change (J.buckets.get p).length+1+(J.patch c).mass ps ≤ (J.buckets.get p).length+J.mass ps+1
      rw [he]
      omega
    · change (J.buckets.get p).length+(J.patch c).mass ps ≤ (J.buckets.get p).length+J.mass ps+1
      omega

theorem applyChanges_mass (J : Journal n) (cs : List (Change n)) (roots : List (Fin n)) (h : roots.Nodup) :
    (applyChanges J cs).out.mass roots ≤ J.mass roots+cs.length := by
  induction cs generalizing J with
  | nil => simp [applyChanges]
  | cons c cs ih =>
    have hPatch := patch_mass J c roots h
    have hTail := ih (J.patch c)
    simpa only [applyChanges,List.length_cons] using
      (show (applyChanges (J.patch c) cs).out.mass roots ≤ J.mass roots+(cs.length+1) by omega)

theorem journal_entries_bound (changes : List (Change n)) :
    (applyChanges (empty n) changes).out.mass (List.finRange n) ≤ changes.length := by
  have h := applyChanges_mass (empty n) changes (List.finRange n) (List.nodup_finRange n)
  have hEmpty : (empty n).mass (List.finRange n) = 0 := by
    simp [Journal.mass,empty,Vector.get,List.map_const',List.sum_replicate_nat]
  rwa [hEmpty,zero_add] at h

end ConvexLean.PolygonVisibility.ParentJournal
