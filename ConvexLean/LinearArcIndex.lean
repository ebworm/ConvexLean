import ConvexLean.SparseGraphIndex
import ConvexLean.CutBuckets

/-! Build successor arrays in linear time from topologically ordered
    vertices with bounded injective raw addresses. -/
namespace ConvexLean.PathRepresentation.ArcList

open Cost (Counted)
open CutSchedule
open scoped BigOperators

variable {N A : Type*} [DecidableEq N] {D : LabeledDAG N A}

structure BoundedOrder (L : ArcList D) where
  nodes : Array N
  raw : N → ℕ
  capacity : ℕ
  raw_bound : ∀ u ∈ nodes.toList, raw u < capacity
  raw_injective : ∀ u ∈ nodes.toList, ∀ v ∈ nodes.toList, raw u = raw v → u = v
  distinct : nodes.toList.Nodup
  sorted : nodes.toList.Pairwise (fun u v => D.rank u ≤ D.rank v)
  endpoints : ∀ u v, D.arc u v → u ∈ nodes.toList ∧ v ∈ nodes.toList
  source_mem : D.source ∈ nodes.toList
  sink_mem : D.sink ∈ nodes.toList

variable {L : ArcList D} (B : BoundedOrder L)

def BoundedOrder.value (v : Fin B.nodes.size) : N := B.nodes[v.val]

def BoundedOrder.addresses : Counted (Array (List (Fin B.nodes.size))) :=
  bucket B.capacity (fun v => B.raw (B.value v)) (List.finRange B.nodes.size)

def BoundedOrder.address (u : N) : Option (Fin B.nodes.size) :=
  (B.addresses.out.getD (B.raw u) []).head?

private theorem BoundedOrder.value_mem (v : Fin B.nodes.size) : B.value v ∈ B.nodes.toList :=
  List.mem_iff_getElem.mpr ⟨v.val,by simpa using v.isLt,by simp [BoundedOrder.value]⟩

theorem BoundedOrder.address_value (v : Fin B.nodes.size) : B.address (B.value v) = some v := by
  have hV := B.value_mem v
  rw [BoundedOrder.address,BoundedOrder.addresses,bucket_get _ _ _ (B.raw_bound _ hV)]
  have hFilter : (List.finRange B.nodes.size).filter (fun w => decide (B.raw (B.value w) = B.raw (B.value v))) = [v] := by
    have hTest (w : Fin B.nodes.size) : B.raw (B.value w) = B.raw (B.value v) ↔ w = v := by
      constructor
      · intro h
        have he := B.raw_injective _ (B.value_mem w) _ hV h
        apply Fin.ext
        exact B.distinct.eq_of_getElem_eq (by simpa using w.isLt) (by simpa using v.isLt)
          (by simpa [BoundedOrder.value] using he)
      · intro h
        rw [h]
    simp only [hTest]
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro w
    simp
  simp [hFilter]

theorem BoundedOrder.address_member {u : N} (h : u ∈ B.nodes.toList) :
    ∃ v, B.address u = some v ∧ B.value v = u := by
  obtain ⟨i,hi,hI⟩ := List.mem_iff_getElem.mp h
  let v : Fin B.nodes.size := ⟨i,by simpa using hi⟩
  have he : B.value v = u := by simpa [BoundedOrder.value,v] using hI
  exact ⟨v,he ▸ B.address_value v,he⟩

theorem BoundedOrder.address_correct {u : N} {v : Fin B.nodes.size} (hU : u ∈ B.nodes.toList)
    (h : B.address u = some v) : B.value v = u := by
  obtain ⟨v',hv',hV⟩ := B.address_member hU
  have he := Option.some.inj (h.symm.trans hv')
  simpa [he] using hV

def BoundedOrder.number (addresses : Array (List (Fin B.nodes.size))) (e : N × N) :
    Option (Fin B.nodes.size × Fin B.nodes.size) := do
  let u ← (addresses.getD (B.raw e.1) []).head?
  let v ← (addresses.getD (B.raw e.2) []).head?
  return (u,v)

theorem BoundedOrder.number_iff {u v : Fin B.nodes.size} :
    (u,v) ∈ L.edges.filterMap (B.number B.addresses.out) ↔ D.arc (B.value u) (B.value v) := by
  simp only [List.mem_filterMap,L.membership]
  constructor
  · rintro ⟨⟨a,b⟩,he,hm⟩
    obtain ⟨ha,hb⟩ := B.endpoints a b he
    obtain ⟨i,hi,hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨j,hj,hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    simpa only [B.address_correct ha hi,B.address_correct hb hj] using he
  · intro h
    refine ⟨(B.value u,B.value v),h,?_⟩
    change (B.address (B.value u)).bind (fun a => (B.address (B.value v)).bind
      (fun b => some (a,b))) = some (u,v)
    simp [B.address_value]

def uniqueSorted {V : Type*} [DecidableEq V] : List V → List V
  | [] => []
  | x :: xs =>
    let tail := uniqueSorted xs
    if tail.head? = some x then tail else x :: tail

theorem uniqueSorted_mem {V : Type*} [DecidableEq V] {xs : List V} {v : V} :
    v ∈ uniqueSorted xs ↔ v ∈ xs := by
  induction xs generalizing v with
  | nil => simp [uniqueSorted]
  | cons x xs ih =>
    by_cases h : (uniqueSorted xs).head? = some x
    · have hm := (ih (v := x)).mp (List.mem_of_getElem? (i := 0)
        (by simpa only [← List.head?_eq_getElem?] using h))
      rw [uniqueSorted,ite_eq_left h,ih (v := v),List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun h => h.symm ▸ hm) id⟩
    · simp [uniqueSorted,h,ih]

theorem uniqueSorted_sublist {V : Type*} [DecidableEq V] (xs : List V) :
    (uniqueSorted xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    by_cases h : (uniqueSorted xs).head? = some x
    · simpa only [uniqueSorted,ite_eq_left h] using ih.cons x
    · simpa only [uniqueSorted,ite_eq_right h] using ih.cons_cons x

theorem uniqueSorted_nodup {V : Type*} [DecidableEq V] [LinearOrder V] {xs : List V}
    (h : xs.Pairwise (· ≤ ·)) : (uniqueSorted xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have hS := List.pairwise_cons.mp h
    by_cases he : (uniqueSorted xs).head? = some x
    · simpa only [uniqueSorted,ite_eq_left he] using ih hS.2
    · rw [uniqueSorted,ite_eq_right he,List.nodup_cons]
      refine ⟨?_,ih hS.2⟩
      intro hMem
      cases hTail : uniqueSorted xs with
      | nil => simp [hTail] at hMem
      | cons y ys =>
        have hYX := hS.1 y (uniqueSorted_mem.mp (hTail.symm ▸ List.mem_cons_self))
        have hOrder := hS.2.sublist (uniqueSorted_sublist xs)
        rw [hTail] at hOrder hMem
        have hXY : y ≤ x := by
          rcases List.mem_cons.mp hMem with rfl | hM
          · exact le_rfl
          · exact (List.pairwise_cons.mp hOrder).1 _ hM
        have hh : y = x := le_antisymm hXY hYX
        exact he (by simp [hTail,hh])

def BoundedOrder.sortedRows : Counted (Array (List (Fin B.nodes.size × Fin B.nodes.size))) :=
  let address := B.addresses
  let es := L.edges.filterMap (B.number address.out)
  let byDest := arrange B.nodes.size (fun e => e.2.val) es
  let bySource := bucket B.nodes.size (fun e => e.1.val) byDest.out
  ⟨bySource.out,address.steps+byDest.steps+bySource.steps+12*L.edges.length+8⟩

def BoundedOrder.rows : Counted (Array (List (Fin B.nodes.size))) :=
  let rs := B.sortedRows
  ⟨Array.ofFn (fun u : Fin B.nodes.size =>
      uniqueSorted ((rs.out.getD u.val []).map Prod.snd)),
    rs.steps+12*L.edges.length+8*B.nodes.size+8⟩

theorem BoundedOrder.rows_steps : B.rows.steps ≤ 52*L.edges.length+32*B.nodes.size+4*B.capacity+32 := by
  let es := L.edges.filterMap (B.number B.addresses.out)
  let byDest := arrange B.nodes.size (fun e => e.2.val) es
  have hLen : es.length ≤ L.edges.length := List.length_filterMap_le _ _
  have hReorder : byDest.out.length = es.length :=
    (arrange_perm _ _ _ (fun e _ => e.2.isLt)).length_eq
  have hAddr : B.addresses.steps = 12*B.nodes.size+4+4*B.capacity := by
    simp [BoundedOrder.addresses,bucket,scatter_steps]
  have hDest : byDest.steps = 16*es.length+8*B.nodes.size+8 := arrange_steps _ _ _
  have hSrc : (bucket B.nodes.size (fun e => e.1.val) byDest.out).steps =
      12*byDest.out.length+4+4*B.nodes.size := by simp [bucket,scatter_steps]
  change B.addresses.steps + byDest.steps + (bucket B.nodes.size _ byDest.out).steps +
    12*L.edges.length+8+12*L.edges.length+8*B.nodes.size+8 ≤ _
  rw [hAddr,hDest,hSrc,hReorder]
  omega

theorem BoundedOrder.row_spec (u v : Fin B.nodes.size) :
    v ∈ B.rows.out.getD u.val [] ↔ D.arc (B.value u) (B.value v) := by
  simp only [BoundedOrder.rows,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left u.isLt,
    Option.getD_some,uniqueSorted_mem,BoundedOrder.sortedRows,List.mem_map]
  rw [← Array.getD_eq_getD_getElem?]
  change (∃ e ∈ (bucket B.nodes.size (fun p : Fin B.nodes.size × Fin B.nodes.size => p.1.val)
    (arrange B.nodes.size (fun p : Fin B.nodes.size × Fin B.nodes.size => p.2.val)
      (L.edges.filterMap (B.number B.addresses.out))).out).out.getD u.val [], e.2 = v) ↔ _
  rw [bucket_get _ _ _ u.isLt]
  constructor
  · rintro ⟨⟨w,z⟩,hE,rfl⟩
    obtain ⟨hM,he⟩ := List.mem_filter.mp hE
    have hW : w = u := Fin.ext (of_decide_eq_true he)
    subst w
    exact B.number_iff.mp ((arrange_mem _ _ _ _).mp hM).1
  · intro h
    exact ⟨(u,v),List.mem_filter.mpr ⟨(arrange_mem _ _ _ _).mpr ⟨B.number_iff.mpr h,v.isLt⟩,by simp⟩,rfl⟩

theorem BoundedOrder.row_distinct (u : Fin B.nodes.size) : (B.rows.out.getD u.val []).Nodup := by
  simp only [BoundedOrder.rows,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left u.isLt,
    Option.getD_some,BoundedOrder.sortedRows]
  apply uniqueSorted_nodup
  rw [List.pairwise_map,← Array.getD_eq_getD_getElem?,bucket_get _ _ _ u.isLt]
  exact (arrange_order _ _ _).filter _

def BoundedOrder.indexed : DagDP.Indexed B.nodes.size := by
  let rs := B.rows.out
  refine ⟨(fun u => rs.getD u.val []),?_,B.row_distinct⟩
  intro u v h
  have he := D.advances ((B.row_spec u v).mp h)
  by_contra! hLE
  rcases hLE.eq_or_lt with rfl | hlt
  · exact (Nat.lt_irrefl _ he).elim
  · have h' := List.pairwise_iff_getElem.mp B.sorted v.val u.val (by simpa using v.isLt)
      (by simpa using u.isLt) hlt
    exact he.not_ge (by simpa [BoundedOrder.value] using h')

theorem BoundedOrder.arcCount_le : B.indexed.arcCount ≤ L.edges.length := by
  let es := L.edges.filterMap (B.number B.addresses.out)
  let byDest := arrange B.nodes.size (fun e => e.2.val) es
  let queued := bucket B.nodes.size (fun e => e.1.val) byDest.out
  have hDest : byDest.out.length = es.length :=
    (arrange_perm _ _ _ (fun e _ => e.2.isLt)).length_eq
  have hSource := (arrange_perm B.nodes.size (fun e => e.1.val) byDest.out
    (fun e _ => e.1.isLt)).length_eq
  rw [arrange_out,List.length_flatten,List.map_ofFn,List.sum_ofFn] at hSource
  simp only [Function.comp_apply] at hSource
  have hRange : List.finRange B.nodes.size = List.ofFn (fun v : Fin B.nodes.size => v) := by
    simp [List.finRange]
  rw [DagDP.Indexed.arcCount,hRange,List.map_ofFn,List.sum_ofFn]
  calc
    (∑ v : Fin B.nodes.size, (B.indexed.successors v).length) ≤
        ∑ v : Fin B.nodes.size, (byDest.out.filter fun e => decide (e.1.val = v.val)).length := by
      apply Finset.sum_le_sum
      intro v _
      have hv : v.val < B.rows.out.size := by simp [BoundedOrder.rows]
      change (B.rows.out.getD v.val []).length ≤ _
      rw [← Array.getElem_eq_getD (h := hv)]
      simp only [BoundedOrder.rows,Array.getElem_ofFn]
      change (uniqueSorted ((queued.out.getD v.val []).map Prod.snd)).length ≤ _
      rw [show queued.out.getD v.val [] = _ from bucket_get _ _ _ v.isLt]
      simpa only [List.length_map] using (uniqueSorted_sublist
        ((byDest.out.filter fun e => decide (e.1.val = v.val)).map Prod.snd)).length_le
    _ = es.length := hSource.trans hDest
    _ ≤ L.edges.length := List.length_filterMap_le _ _

def BoundedOrder.code (a : N) : Fin B.nodes.size :=
  (B.address a).getD ⟨0,by simpa using List.length_pos_of_mem B.source_mem⟩

theorem BoundedOrder.value_code {a : N} (h : a ∈ B.nodes.toList) : B.value (B.code a) = a := by
  obtain ⟨v,hV,hValue⟩ := B.address_member h
  simpa only [BoundedOrder.code,hV,Option.getD_some] using hValue

theorem BoundedOrder.code_value (v : Fin B.nodes.size) : B.code (B.value v) = v := by
  simp [BoundedOrder.code,B.address_value]

theorem BoundedOrder.walk_decode {u v : Fin B.nodes.size} {xs : List (Fin B.nodes.size)}
    (h : Walk B.indexed.Arc u v xs) : Walk D.arc (B.value u) (B.value v) (xs.map B.value) := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons ((B.row_spec _ _).mp ha) ih

theorem BoundedOrder.walk_code {u v : N} {xs : List N} (h : Walk D.arc u v xs) :
    Walk B.indexed.Arc (B.code u) (B.code v) (xs.map B.code) := by
  induction h with
  | nil => exact .nil _
  | @cons u v w vs ha ht ih =>
    obtain ⟨hu,hv⟩ := B.endpoints u v ha
    apply Walk.cons _ ih
    apply (B.row_spec _ _).mpr
    simpa only [B.value_code hu,B.value_code hv] using ha

private theorem BoundedOrder.walk_mem {u v : N} {xs : List N} (h : Walk D.arc u v xs) :
    ∀ x ∈ xs, x ∈ B.nodes.toList := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (B.endpoints _ _ ha).2
    · exact ih _ hx

theorem BoundedOrder.spells_iff (word : List A) :
    (∃ path, Walk B.indexed.Arc (B.code D.source) (B.code D.sink) path ∧
      path.filterMap (D.label ∘ B.value) = word) ↔ D.Spells word := by
  constructor
  · rintro ⟨path,hPath,hRead⟩
    have h := B.walk_decode hPath
    rw [B.value_code B.source_mem,B.value_code B.sink_mem] at h
    exact ⟨_,h,by simpa [LabeledDAG.read,List.filterMap_map] using hRead⟩
  · rintro ⟨path,hPath,hRead⟩
    refine ⟨path.map B.code,B.walk_code hPath,?_⟩
    rw [← hRead,LabeledDAG.read,List.filterMap_map]
    apply List.filterMap_congr rfl
    intro u hu
    simp only [Function.comp_apply,B.value_code (B.walk_mem hPath u hu)]

end ConvexLean.PathRepresentation.ArcList

