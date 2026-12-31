import ConvexLean.CutEventSources
import ConvexLean.OfflineGrid
import ConvexLean.SparseCutOrder

/-! Monotone traces use the original operation index as their time coordinate. -/
namespace ConvexLean.CutSchedule.CutMarkOrder

open OccupiedCells OfflineTimeTree

def phases : Kind → ℕ
  | .initial => 0
  | .change => 1
  | .split => 2

def ascending : Kind → Bool
  | .initial => true
  | .change | .split => false

def WriteOrder (a b : Operation) : Prop :=
  ∀ y x z flag, a = .write y x flag → b = .write y z flag →
    if flag then x < z else z < x

private theorem row_write_order {A : Arrays} {y : ℕ} (hy : y < A.side) :
    (row A y (eventsAt A y)).Pairwise WriteOrder := by
  unfold row
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [List.pairwise_map]
    apply (initial_keys_strict hy).imp
    intro x z hx _ _ _ flag ha hb
    cases ha
    cases hb
    exact hx
  · rw [List.pairwise_map]
    apply (squash_descending (by simpa using keysOf_order hy .change)).imp
    intro x z hx _ _ _ flag ha hb
    cases ha
    cases hb
    exact hx
  · intro a ha b hb _ _ _ flag he hf
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
    cases he
    cases hf
  · apply List.pairwise_of_forall_mem_list
    intro a ha b _ _ _ _ flag he _
    cases h : A.g y with
    | none => simp [h] at ha
    | some last =>
      rw [h] at ha
      obtain ⟨lo,hi,rfl,_,_⟩ := partition_nonempty y (last+1) _ ha
      cases he
  · intro a _ b hb _ _ _ flag _ he
    cases h : A.g y with
    | none => simp [h] at hb
    | some last =>
      rw [h] at hb
      obtain ⟨lo,hi,rfl,_,_⟩ := partition_nonempty y (last+1) _ hb
      cases he

theorem program_write_order (A : Arrays) : (program A).out.Pairwise WriteOrder := by
  change (List.ofFn fun y : Fin A.side => row A y.val (eventsAt A y.val)).flatten.Pairwise _
  rw [List.pairwise_flatten]
  constructor
  · intro r hr
    obtain ⟨y,rfl⟩ := List.mem_ofFn.mp hr
    exact row_write_order y.isLt
  · rw [List.pairwise_ofFn]
    intro i j hij a ha b hb y x z flag he hf
    have hA := row_position _ _ _ ha
    have hB := row_position _ _ _ hb
    rw [he] at hA
    rw [hf] at hB
    exact (Fin.ne_of_lt hij (Fin.ext (hA.symm.trans hB))).elim

def At (A : Arrays) (kind : Kind) (p : Mark) (time : ℕ) : Prop :=
  ∃ op, (program A).out[time]? = some op ∧ op.position = p.1 ∧
    op.phase = phases kind ∧ p.2 ∈ keysAt (some op)

theorem At.inside {A : Arrays} {kind : Kind} {p : Mark} {time : ℕ}
    (h : At A kind p time) (hG : ∀ y x, A.g y = some x → x < A.side) :
    time < 2 ^ padHeight A.side ∧ p.2 < 2 ^ padHeight A.side := by
  obtain ⟨op,ht,_,_,hk⟩ := h
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp ht
  have hK := program_mark_bound hG (List.mem_iff_getElem.mpr ⟨_,hi,he⟩) hk
  exact ⟨hi.trans_le ((program_length_le A).trans (padHeight_fits A.side)),
    hK.trans_le ((by omega : A.side ≤ 6*A.side).trans (padHeight_fits A.side))⟩

private theorem write_zero {op : Operation} (h : op.phase = 0) :
    ∃ y x, op = .write y x true := by
  cases op with
  | write y x flag => cases flag <;> simp_all [Operation.phase]
  | query => simp [Operation.phase] at h

private theorem write_one {op : Operation} (h : op.phase = 1) :
    ∃ y x, op = .write y x false := by
  cases op with
  | write y x flag => cases flag <;> simp_all [Operation.phase]
  | query => simp [Operation.phase] at h

private theorem query_two {op : Operation} (h : op.phase = 2) :
    ∃ y lo hi, op = .query y lo hi := by
  cases op with
  | write y x flag => cases flag <;> simp [Operation.phase] at h
  | query y lo hi => exact ⟨y,lo,hi,rfl⟩

private theorem query_contains {A : Arrays} {y lo hi k : ℕ}
    (hOp : Operation.query y lo hi ∈ (program A).out) (hk : k ∈ keysAt (some (.query y lo hi))) :
    lo ≤ k ∧ k < hi := by
  have hlt : lo < hi := operation_well hOp
  have hLe : lo ≤ hi-1 := by omega
  simp [keysAt,squash_mem,min_eq_left hLe,max_eq_right hLe] at hk
  rcases hk with rfl | rfl <;> omega

theorem At.time_order {A : Arrays} {kind : Kind} {p q : Mark} {i j : ℕ}
    (hp : At A kind p i) (hq : At A kind q j) (hPos : p.1 ≤ q.1)
    (hTie : p.1 = q.1 → if ascending kind then p.2 ≤ q.2 else q.2 ≤ p.2) : i ≤ j := by
  by_contra! hji
  obtain ⟨a,ha,hA,hPhaseA,hKeyA⟩ := hp
  obtain ⟨b,hb,hB,hPhaseB,hKeyB⟩ := hq
  obtain ⟨hli,hea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hlj,heb⟩ := List.getElem?_eq_some_iff.mp hb
  have hOrder := List.pairwise_iff_getElem.mp (program_positions A) j i hlj hli hji
  rw [heb,hea,hA,hB] at hOrder
  have he := Nat.le_antisymm hPos hOrder
  have hKey := hTie he
  have hSame : a.position = b.position := hA.trans (he.trans hB.symm)
  cases kind with
  | initial =>
    obtain ⟨y,x,rfl⟩ := write_zero hPhaseA
    obtain ⟨z,w,rfl⟩ := write_zero hPhaseB
    change y = z at hSame
    subst z
    have hW := List.pairwise_iff_getElem.mp (program_write_order A) j i hlj hli hji
    rw [heb,hea] at hW
    have hlt : w < x := hW y w x true rfl rfl
    simp [keysAt] at hKeyA hKeyB
    simp [ascending,hKeyA,hKeyB] at hKey
    omega
  | change =>
    obtain ⟨y,x,rfl⟩ := write_one hPhaseA
    obtain ⟨z,w,rfl⟩ := write_one hPhaseB
    change y = z at hSame
    subst z
    have hW := List.pairwise_iff_getElem.mp (program_write_order A) j i hlj hli hji
    rw [heb,hea] at hW
    have hlt : x < w := hW y w x false rfl rfl
    simp [keysAt] at hKeyA hKeyB
    simp [ascending,hKeyA,hKeyB] at hKey
    omega
  | split =>
    obtain ⟨y,alo,ahi,rfl⟩ := query_two hPhaseA
    obtain ⟨z,blo,bhi,rfl⟩ := query_two hPhaseB
    change y = z at hSame
    subst z
    have hQ := List.pairwise_iff_getElem.mp (SparseCutOrder.program_query_order A) j i hlj hli hji
    rw [heb,hea] at hQ
    have hSep := hQ y blo bhi alo ahi rfl rfl
    have hC₁ := query_contains (List.mem_iff_getElem.mpr ⟨i,hli,hea⟩) hKeyA
    have hC₂ := query_contains (List.mem_iff_getElem.mpr ⟨j,hlj,heb⟩) hKeyB
    simp [ascending] at hKey
    omega

theorem At.unique {A : Arrays} {kind : Kind} {p : Mark} {i j : ℕ}
    (h : At A kind p i) (h' : At A kind p j) : i = j :=
  Nat.le_antisymm (h.time_order h' le_rfl (by intro _; cases kind <;> exact le_rfl))
    (h'.time_order h le_rfl (by intro _; cases kind <;> exact le_rfl))

noncomputable def trace (A : Arrays) (kind : Kind) (positions : List Mark) : List Mark :=
  positions.filterMap fun p =>
    open Classical in if h : ∃ t, At A kind p t then some (h.choose,p.2) else none

theorem trace_mem {A : Arrays} {kind : Kind} {ps : List Mark} {m : Mark} :
    m ∈ trace A kind ps ↔ ∃ p ∈ ps, At A kind p m.1 ∧ m.2 = p.2 := by
  classical
  unfold trace
  rw [List.mem_filterMap]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  split
  · rename_i h
    constructor
    · intro he
      have hm := Option.some.inj he
      cases hm
      exact ⟨h.choose_spec,rfl⟩
    · rintro ⟨hm,hKey⟩
      exact congrArg some (Prod.ext (h.choose_spec.unique hm) hKey.symm)
  · rename_i h
    constructor
    · intro he
      contradiction
    · rintro ⟨hm,_⟩
      exact (h ⟨_,hm⟩).elim

theorem trace_length (A : Arrays) (kind : Kind) (ps : List Mark) :
    (trace A kind ps).length ≤ ps.length := List.length_filterMap_le ..

theorem trace_inside {A : Arrays} (hG : ∀ y x, A.g y = some x → x < A.side)
    (kind : Kind) (ps : List Mark) : Inside (2 ^ padHeight A.side) (trace A kind ps) := by
  intro m hm
  obtain ⟨p,_,ha,hk⟩ := trace_mem.mp hm
  rw [hk]
  exact ha.inside hG

theorem trace_order {A : Arrays} {kind : Kind} {ps : List Mark} {dir : Bool}
    (h : ps.Pairwise fun p q => p.1 ≤ q.1 ∧ (if dir then p.2 ≤ q.2 else q.2 ≤ p.2) ∧
      (p.1 = q.1 → if ascending kind then p.2 ≤ q.2 else q.2 ≤ p.2)) :
    Monotone dir (trace A kind ps) := by
  classical
  unfold trace OccupiedCells.Monotone
  rw [List.pairwise_filterMap]
  apply h.imp
  intro p q hPQ m hm n hn
  have hRead (u v : Mark)
      (he : (if h : ∃ t, At A kind u t then some (h.choose,u.2) else none) = some v) :
      At A kind u v.1 ∧ v.2 = u.2 := by
    obtain ⟨w,hw,hwA,hwK⟩ := trace_mem.mp (show v ∈ trace A kind [u] from
      List.mem_filterMap.mpr ⟨u,by simp,he⟩)
    have : w = u := List.mem_singleton.mp hw
    subst w
    exact ⟨hwA,hwK⟩
  obtain ⟨hmA,hmK⟩ := hRead p m hm
  obtain ⟨hnA,hnK⟩ := hRead q n hn
  exact ⟨hmA.time_order hnA hPQ.1 hPQ.2.2,by simpa only [hmK,hnK] using hPQ.2.1⟩

theorem trace_monotone {A : Arrays} {kind : Kind} {ps : List Mark}
    (h : Monotone (ascending kind) ps) : Monotone (ascending kind) (trace A kind ps) :=
  trace_order (h.imp fun hp => ⟨hp.1,hp.2,fun _ => hp.2⟩)

theorem trace_strict_positions {A : Arrays} {kind : Kind} {ps : List Mark} {dir : Bool}
    (hPos : ps.Pairwise fun p q => p.1 < q.1) (h : Monotone dir ps) :
    Monotone dir (trace A kind ps) :=
  trace_order ((hPos.and h).imp fun hp => ⟨hp.2.1,hp.2.2,fun he => (hp.1.ne he).elim⟩)

theorem mark_iff (A : Arrays) (m : Mark) :
    m ∈ marks (fun i => (program A).out.toArray[i]?) 0 (padHeight A.side) ↔
      ∃ kind pos, At A kind (pos,m.2) m.1 := by
  simp only [marks,List.mem_flatMap,List.mem_range,List.mem_map,Nat.zero_add]
  constructor
  · rintro ⟨i,hi,k,hk,rfl⟩
    cases h : (program A).out.toArray[i]? with
    | none => simp [h,keysAt] at hk
    | some op =>
      have he : (program A).out[i]? = some op := by simpa using h
      cases op with
      | write y x flag =>
        cases flag
        · exact ⟨.change,y,_,he,rfl,rfl,by simpa [h] using hk⟩
        · exact ⟨.initial,y,_,he,rfl,rfl,by simpa [h] using hk⟩
      | query y lo hi => exact ⟨.split,y,_,he,rfl,rfl,by simpa [h] using hk⟩
  · rintro ⟨kind,pos,op,ht,_,_,hk⟩
    have hi := (List.getElem?_eq_some_iff.mp ht).1
    refine ⟨m.1,hi.trans_le ((program_length_le A).trans (padHeight_fits A.side)),m.2,?_,by cases m; rfl⟩
    have he : (program A).out.toArray[m.1]? = some op := by simpa using ht
    rw [he]
    exact hk

end ConvexLean.CutSchedule.CutMarkOrder
