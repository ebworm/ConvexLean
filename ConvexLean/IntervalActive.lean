import ConvexLean.Cost
import Mathlib.Data.List.Basic
import Init.Data.Vector.OfFn

/-! Indexed active intervals for one point's slope sweep. Each occurrence
    owns a slot, so opening and closing it needs a constant number of word
    operations. Removing all active intervals traverses only those removed. -/
namespace ConvexLean.IntervalActive

open Cost (Counted)

variable {m : Nat}

abbrev Id (m : Nat) := Fin m

structure Links (m : Nat) where
  previous : Vector (Option (Id m)) m
  next : Vector (Option (Id m)) m

structure Active (m : Nat) where
  links : Links m
  head : Option (Id m)
  depth : Nat

def Links.prev (l : Links m) (id : Id m) : Option (Id m) := l.previous[id.val]

def Links.succ (l : Links m) (id : Id m) : Option (Id m) := l.next[id.val]

def Links.setPrev (l : Links m) (id : Id m) (value : Option (Id m)) : Links m :=
  { l with previous := l.previous.set id.val value id.isLt }

def Links.setSucc (l : Links m) (id : Id m) (value : Option (Id m)) : Links m :=
  { l with next := l.next.set id.val value id.isLt }

@[simp] theorem Links.prev_setPrev (l : Links m) (id probe : Id m) (value : Option (Id m)) :
    (l.setPrev id value).prev probe = if probe = id then value else l.prev probe := by
  by_cases he : probe = id
  · subst probe
    simp [Links.prev, Links.setPrev]
  · have hn : id.val ≠ probe.val := fun h => he (Fin.ext h.symm)
    simp [Links.prev, Links.setPrev, he, Vector.getElem_set_ne _ _ hn]

@[simp] theorem Links.succ_setSucc (l : Links m) (id probe : Id m) (value : Option (Id m)) :
    (l.setSucc id value).succ probe = if probe = id then value else l.succ probe := by
  by_cases he : probe = id
  · subst probe
    simp [Links.succ, Links.setSucc]
  · have hn : id.val ≠ probe.val := fun h => he (Fin.ext h.symm)
    simp [Links.succ, Links.setSucc, he, Vector.getElem_set_ne _ _ hn]

@[simp] theorem Links.prev_setSucc (l : Links m) (id probe : Id m) (value : Option (Id m)) :
    (l.setSucc id value).prev probe = l.prev probe := rfl

@[simp] theorem Links.succ_setPrev (l : Links m) (id probe : Id m) (value : Option (Id m)) :
    (l.setPrev id value).succ probe = l.succ probe := rfl

def Active.empty (m : Nat) : Counted (Active m) :=
  ⟨⟨⟨Vector.replicate m none, Vector.replicate m none⟩, none, 0⟩, 16 * m + 8⟩

def Active.clear (l : Active m) : Active m := ⟨l.links, none, 0⟩

def Active.open (l : Active m) (id : Id m) : Counted (Active m) :=
  let own := (l.links.setPrev id none).setSucc id l.head
  let next := match l.head with
    | none => own
    | some first => own.setPrev first (some id)
  ⟨⟨next, some id, l.depth + 1⟩, 32⟩

private def Links.bridge (l : Links m) (p q : Option (Id m)) : Links m :=
  let left := match p with
    | none => l
    | some before => l.setSucc before q
  match q with
  | none => left
  | some after => left.setPrev after p

private theorem Links.prev_bridge (l : Links m) (p q : Option (Id m)) (u : Id m) :
    (l.bridge p q).prev u = if q = some u then p else l.prev u := by
  cases p <;> cases q <;> simp [Links.bridge, eq_comm]

private theorem Links.succ_bridge (l : Links m) (p q : Option (Id m)) (u : Id m) :
    (l.bridge p q).succ u = if p = some u then q else l.succ u := by
  cases p <;> cases q <;> simp [Links.bridge, eq_comm]

def Active.close (l : Active m) (id : Id m) : Counted (Active m) :=
  let p := l.links.prev id
  let q := l.links.succ id
  let head := if p.isNone then q else l.head
  ⟨⟨l.links.bridge p q, head, l.depth - 1⟩, 40⟩

def firstOr (x y : Option (Id m)) : Option (Id m) :=
  match x with
  | none => y
  | some a => some a

@[simp] theorem firstOr_none (x : Option (Id m)) : firstOr x none = x := by cases x <;> rfl

def Segment (l : Links m) (before : Option (Id m)) : List (Id m) → Option (Id m) → Prop
  | [], _ => True
  | v :: vs, after => l.prev v = before ∧ l.succ v = firstOr vs.head? after ∧ Segment l (some v) vs after

structure Valid (l : Active m) (ids : List (Id m)) : Prop where
  distinct : ids.Nodup
  head_eq : l.head = ids.head?
  depth_eq : l.depth = ids.length
  links_exact : Segment l.links none ids none

theorem Active.empty_valid (m : Nat) : Valid (Active.empty m).out [] := ⟨List.nodup_nil, rfl, rfl, trivial⟩

theorem Active.clear_valid (l : Active m) : Valid l.clear [] := ⟨List.nodup_nil, rfl, rfl, trivial⟩

private theorem segment_congr {l l' : Links m} {before after : Option (Id m)} {ids : List (Id m)}
    (h : Segment l before ids after) (hp : ∀ id ∈ ids, l'.prev id = l.prev id)
    (hn : ∀ id ∈ ids, l'.succ id = l.succ id) : Segment l' before ids after := by
  induction ids generalizing before with
  | nil => trivial
  | cons id ids ih =>
    exact ⟨(hp id List.mem_cons_self).trans h.1, (hn id List.mem_cons_self).trans h.2.1,
      ih h.2.2 (fun id hm => hp id (List.mem_cons_of_mem _ hm)) (fun id hm => hn id (List.mem_cons_of_mem _ hm))⟩

private theorem firstOr_head_append (xs ys : List (Id m)) (after : Option (Id m)) :
    firstOr (xs ++ ys).head? after = firstOr xs.head? (firstOr ys.head? after) := by
  cases xs <;> rfl

private theorem firstOr_last_cons (x : Id m) (xs : List (Id m)) (before : Option (Id m)) :
    firstOr (x :: xs).getLast? before = firstOr xs.getLast? (some x) := by
  cases xs <;> rfl

private theorem segment_append (l : Links m) (before after : Option (Id m)) (xs ys : List (Id m)) :
    Segment l before (xs ++ ys) after ↔
      Segment l before xs (firstOr ys.head? after) ∧ Segment l (firstOr xs.getLast? before) ys after := by
  induction xs generalizing before with
  | nil => simp [Segment, firstOr]
  | cons x xs ih =>
    simp only [List.cons_append, Segment, firstOr_head_append, ih, firstOr_last_cons, and_assoc]

theorem Active.open_valid {s : Active m} {ids : List (Id m)} (h : Valid s ids) {id : Id m}
    (hFresh : id ∉ ids) : Valid (s.open id).out (id :: ids) := by
  refine ⟨List.nodup_cons.mpr ⟨hFresh, h.distinct⟩, rfl, ?_, ?_⟩
  · change s.depth + 1 = ids.length + 1
    rw [h.depth_eq]
  · cases ids with
    | nil => simp [Active.open, h.head_eq, Segment, firstOr]
    | cons first tail =>
      have hid : id ≠ first := fun he => hFresh (by simp [he])
      have ht : first ∉ tail := (List.nodup_cons.mp h.distinct).1
      have hi : id ∉ tail := fun hm => hFresh (List.mem_cons_of_mem _ hm)
      let new := (((s.links.setPrev id none).setSucc id (some first)).setPrev first (some id))
      have hh : Segment new (some first) tail none :=
        segment_congr h.links_exact.2.2 (fun u hu => by
          have hf : u ≠ first := fun he => ht (he ▸ hu)
          have hv : u ≠ id := fun he => hi (he ▸ hu)
          simp [new, hf, hv]) (fun u hu => by
            have hv : u ≠ id := fun he => hi (he ▸ hu)
            simp [new, hv])
      have hSegment : Segment new none (id :: first :: tail) none := by
        refine ⟨by simp [new, hid], by simp [new, firstOr], by simp [new], ?_, hh⟩
        simpa [new, hid.symm] using h.links_exact.2.1
      simpa only [Active.open, h.head_eq, List.head?_cons] using hSegment

private theorem rewire_first {l l' : Links m} {before before' after : Option (Id m)} {ids : List (Id m)}
    (nodup : ids.Nodup) (h : Segment l before ids after)
    (hp : ∀ id ∈ ids, l'.prev id = if ids.head? = some id then before' else l.prev id)
    (hn : ∀ id ∈ ids, l'.succ id = l.succ id) : Segment l' before' ids after := by
  cases ids with
  | nil => trivial
  | cons id ids =>
    refine ⟨by simpa using hp id List.mem_cons_self, (hn id List.mem_cons_self).trans h.2.1, ?_⟩
    apply segment_congr h.2.2 _ (fun u hu => hn u (List.mem_cons_of_mem _ hu))
    intro u hu
    have hNe : id ≠ u := fun he => (List.nodup_cons.mp nodup).1 (he.symm ▸ hu)
    simpa [hNe] using hp u (List.mem_cons_of_mem _ hu)

private theorem rewire_last {l l' : Links m} {before after after' : Option (Id m)} {ids : List (Id m)}
    (nodup : ids.Nodup) (h : Segment l before ids after)
    (hp : ∀ id ∈ ids, l'.prev id = l.prev id)
    (hn : ∀ id ∈ ids, l'.succ id = if ids.getLast? = some id then after' else l.succ id) :
    Segment l' before ids after' := by
  induction ids generalizing before with
  | nil => trivial
  | cons id ids ih =>
    refine ⟨(hp id List.mem_cons_self).trans h.1, ?_, ?_⟩
    · cases ids with
      | nil => simpa [firstOr] using hn id List.mem_cons_self
      | cons next tail =>
        have hNo : (next :: tail).getLast? ≠ some id := by
          intro he
          exact (List.nodup_cons.mp nodup).1 (List.mem_of_getLast? he)
        exact (by simpa [hNo] using hn id List.mem_cons_self : l'.succ id = l.succ id).trans h.2.1
    · cases ids with
      | nil => trivial
      | cons next tail =>
        refine ih (List.nodup_cons.mp nodup).2 h.2.2 (fun u hu => hp u (List.mem_cons_of_mem _ hu)) ?_
        intro u hu
        exact hn u (List.mem_cons_of_mem _ hu)

theorem Active.close_valid {s : Active m} {before after : List (Id m)} {id : Id m}
    (h : Valid s (before ++ id :: after)) : Valid (s.close id).out (before ++ after) := by
  have hSplit := (segment_append s.links none none before (id :: after)).mp h.links_exact
  let p := before.getLast?
  let q := after.head?
  have hp : s.links.prev id = p := by
    have he : firstOr before.getLast? none = p := firstOr_none _
    exact hSplit.2.1.trans he
  have hq : s.links.succ id = q := by
    have he : firstOr after.head? none = q := firstOr_none _
    exact hSplit.2.2.1.trans he
  have hNoDup := List.nodup_append.mp h.distinct
  have hAfter := (List.nodup_cons.mp hNoDup.2.1).2
  have hDistinct : (before ++ after).Nodup :=
    List.nodup_append.mpr ⟨hNoDup.1, hAfter, fun a ha b hb => hNoDup.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
  have hDepth : s.depth - 1 = (before ++ after).length := by
    simp only [h.depth_eq, List.length_append, List.length_cons]
    omega
  let linked := s.links.bridge p q
  have hLeftOld : Segment s.links none before (some id) := hSplit.1
  have hLeftNew : Segment linked none before (firstOr after.head? none) := by
    apply rewire_last hNoDup.1 hLeftOld
    · intro u hu
      have hNe : q ≠ some u := by
        intro he
        obtain ⟨us, hAfterId⟩ := List.head?_eq_some_iff.mp he
        exact hNoDup.2.2 u hu u (List.mem_cons_of_mem _ (by simp [hAfterId])) rfl
      simp [linked, Links.prev_bridge, hNe]
    · intro u hu
      have he : firstOr after.head? none = q := firstOr_none _
      simp only [linked, Links.succ_bridge, he, p]
  have hRightNew : Segment linked (firstOr before.getLast? none) after none := by
    apply rewire_first hAfter hSplit.2.2.2
    · intro u hu
      have he : firstOr before.getLast? none = p := firstOr_none _
      simp only [linked, Links.prev_bridge, he, q]
    · intro u hu
      have hNe : p ≠ some u := fun he => hNoDup.2.2 u (List.mem_of_getLast? he) u (List.mem_cons_of_mem _ hu) rfl
      simp [linked, Links.succ_bridge, hNe]
  rw [show (s.close id).out = ⟨linked, if p.isNone then q else s.head, s.depth - 1⟩ by simp [Active.close, hp, hq, linked]]
  refine ⟨hDistinct, ?_, hDepth, (segment_append _ _ _ _ _).mpr ⟨hLeftNew, hRightNew⟩⟩
  cases before with
  | nil => rfl
  | cons b bs => simp [p, q, h.head_eq]

def drain (l : Links m) : Nat → Option (Id m) → Vector Bool m → Counted (Vector Bool m)
  | 0, _, alive => ⟨alive, 4⟩
  | _ + 1, none, alive => ⟨alive, 4⟩
  | fuel + 1, some id, alive =>
    let rest := drain l fuel (l.succ id) (alive.set id.val false id.isLt)
    ⟨rest.out, rest.steps + 16⟩

private theorem drain_from_segment {l : Links m} {before : Option (Id m)} {ids : List (Id m)}
    (h : Segment l before ids none) (alive : Vector Bool m) :
    let out := drain l ids.length ids.head? alive
    out.steps = 16 * ids.length + 4 ∧
      ∀ i : Id m, out.out[i.val] = if i ∈ ids then false else alive[i.val] := by
  induction ids generalizing alive before with
  | nil => simp [drain]
  | cons id ids ih =>
    let off := alive.set id.val false id.isLt
    obtain ⟨hSteps, hAlive⟩ := ih h.2.2 off
    have hLink : l.succ id = ids.head? := by
      rw [h.2.1]
      cases ids <;> rfl
    simp only [List.length_cons, List.head?_cons, drain, hLink]
    refine ⟨by rw [hSteps, Nat.mul_succ], ?_⟩
    intro i
    change (drain l ids.length ids.head? off).out[i.val] = _
    rw [hAlive i]
    by_cases hEq : i = id
    · subst i
      simp [off]
    · have hn : id.val ≠ i.val := fun he => hEq (Fin.ext he.symm)
      simp [off, hEq, Vector.getElem_set_ne _ _ hn]

def Active.delete (state : Active m) (alive : Vector Bool m) : Counted (Active m × Vector Bool m) :=
  let result := drain state.links state.depth state.head alive
  ⟨(state.clear, result.out), result.steps + 8⟩

theorem Active.delete_spec {s : Active m} {ids : List (Id m)} (h : Valid s ids) (alive : Vector Bool m) :
    let result := s.delete alive
    Valid result.out.1 [] ∧ result.steps = 16 * ids.length + 12 ∧
      ∀ i : Id m, result.out.2[i.val] = if i ∈ ids then false else alive[i.val] := by
  obtain ⟨hs, hr⟩ := drain_from_segment h.links_exact alive
  exact ⟨s.clear_valid, by simp only [Active.delete, h.depth_eq, h.head_eq, hs],
    by simpa only [Active.delete, h.depth_eq, h.head_eq] using hr⟩

end ConvexLean.IntervalActive
