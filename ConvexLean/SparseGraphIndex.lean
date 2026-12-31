import ConvexLean.SparseAssemblyOrder
import ConvexLean.DagDP
import Mathlib.Data.List.Dedup

/-! A finite arc list gives an indexed representation of the same path
    language. This adapter uses list lookups; its purpose is semantic
    validation of the sparse assembly. -/
namespace ConvexLean.PathRepresentation

open Cost (Counted)

structure ArcList {N A : Type*} (D : LabeledDAG N A) where
  edges : List (N × N)
  membership : ∀ {u v}, (u,v) ∈ edges ↔ D.arc u v

namespace ArcList

variable {N A : Type*} [DecidableEq N] {D : LabeledDAG N A} (L : ArcList D)

def nodeList : List N :=
  (D.source :: D.sink :: L.edges.flatMap (fun e => [e.1,e.2])).dedup

def order : List N :=
  (Cost.sort (fun a b => decide (D.rank a ≤ D.rank b)) 16 L.nodeList).out

theorem order_perm : L.order.Perm L.nodeList := Cost.sort_perm _ _ _

theorem order_nodup : L.order.Nodup := L.order_perm.symm.nodup (List.nodup_dedup _)

theorem order_sorted : L.order.Pairwise (fun a b => D.rank a ≤ D.rank b) := by
  have h := Cost.sort_pairwise (fun a b => decide (D.rank a ≤ D.rank b)) 16 L.nodeList
    (fun _ _ _ h₁ h₂ => decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂)))
    (fun a b => by
      rcases le_total (D.rank a) (D.rank b) with h | h <;> simp [h])
  exact h.imp (fun h => of_decide_eq_true h)

theorem source_mem : D.source ∈ L.order := L.order_perm.mem_iff.mpr (by simp [nodeList])

theorem sink_mem : D.sink ∈ L.order := L.order_perm.mem_iff.mpr (by simp [nodeList])

theorem endpoints_mem {u v : N} (h : D.arc u v) : u ∈ L.order ∧ v ∈ L.order := by
  have hm := L.membership.mpr h
  constructor
  · apply L.order_perm.mem_iff.mpr
    exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨(u,v),hm,by simp⟩)))
  · apply L.order_perm.mem_iff.mpr
    exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨(u,v),hm,by simp⟩)))

def decode (v : Fin L.order.length) : N := L.order[v.val]

def code (v : N) : Fin L.order.length :=
  if h : L.order.idxOf v < L.order.length then ⟨L.order.idxOf v,h⟩
  else ⟨0,List.length_pos_of_mem L.source_mem⟩

theorem decode_code {v : N} (h : v ∈ L.order) : L.decode (L.code v) = v := by
  have hi := List.idxOf_lt_length_of_mem h
  simp [code, decode, hi]

theorem code_decode (v : Fin L.order.length) : L.code (L.decode v) = v := by
  have hi : L.order.idxOf (L.decode v) = v.val := L.order_nodup.idxOf_getElem _ _
  apply Fin.ext
  simp [code,hi,v.isLt]

theorem order_advances {u v : Fin L.order.length} (h : D.arc (L.decode u) (L.decode v)) : u < v := by
  by_contra! hLE
  rcases hLE.eq_or_lt with rfl | hlt
  · exact (Nat.lt_irrefl _ (D.advances h)).elim
  · have hRank := List.pairwise_iff_getElem.mp L.order_sorted v.val u.val v.isLt u.isLt hlt
    exact (D.advances h).not_ge hRank

def successors (u : Fin L.order.length) : List (Fin L.order.length) :=
  ((L.edges.filter (fun e => decide (e.1 = L.decode u))).map fun e => L.code e.2).dedup

theorem successors_arc {u v : Fin L.order.length} :
    v ∈ L.successors u ↔ D.arc (L.decode u) (L.decode v) := by
  simp only [successors,List.mem_dedup,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,y⟩,⟨hm,rfl⟩,rfl⟩
    have he := L.membership.mp hm
    simpa only [L.decode_code (L.endpoints_mem he).2] using he
  · intro he
    exact ⟨_,⟨L.membership.mpr he,rfl⟩,L.code_decode v⟩

def indexed : DagDP.Indexed L.order.length :=
  ⟨L.successors,(fun h => L.order_advances (L.successors_arc.mp h)),
    fun _ => List.nodup_dedup _⟩

theorem walk_decode {u v : Fin L.order.length} {xs : List (Fin L.order.length)}
    (h : Walk L.indexed.Arc u v xs) : Walk D.arc (L.decode u) (L.decode v) (xs.map L.decode) := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons (L.successors_arc.mp ha) ih

theorem walk_code {u v : N} {xs : List N} (h : Walk D.arc u v xs) :
    Walk L.indexed.Arc (L.code u) (L.code v) (xs.map L.code) := by
  induction h with
  | nil => exact .nil _
  | @cons u p v tail ha ht ih =>
    have hb : D.arc (L.decode (L.code u)) (L.decode (L.code p)) := by
      obtain ⟨hu,hp⟩ := L.endpoints_mem ha
      rw [L.decode_code hu,L.decode_code hp]
      exact ha
    exact .cons (L.successors_arc.mpr hb) ih

private theorem walk_nodes_mem {u v : N} {xs : List N} (h : Walk D.arc u v xs) :
    ∀ x ∈ xs, x ∈ L.order := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (L.endpoints_mem ha).2
    · exact ih _ hx

theorem spells_iff (word : List A) :
    (∃ path, Walk L.indexed.Arc (L.code D.source) (L.code D.sink) path ∧
      path.filterMap (D.label ∘ L.decode) = word) ↔ D.Spells word := by
  constructor
  · rintro ⟨path,hPath,hRead⟩
    have h := L.walk_decode hPath
    rw [L.decode_code L.source_mem,L.decode_code L.sink_mem] at h
    exact ⟨_,h,by simpa [LabeledDAG.read,List.filterMap_map] using hRead⟩
  · rintro ⟨path,hPath,hRead⟩
    refine ⟨path.map L.code,L.walk_code hPath,?_⟩
    rw [← hRead,LabeledDAG.read,List.filterMap_map]
    apply List.filterMap_congr rfl
    intro u hu
    simp only [Function.comp_apply,L.decode_code (L.walk_nodes_mem hPath u hu)]

theorem indexed_unambiguous (h : D.Unambiguous) {xs ys : List (Fin L.order.length)}
    (hX : Walk L.indexed.Arc (L.code D.source) (L.code D.sink) xs)
    (hY : Walk L.indexed.Arc (L.code D.source) (L.code D.sink) ys)
    (hRead : xs.filterMap (D.label ∘ L.decode) = ys.filterMap (D.label ∘ L.decode)) :
    xs = ys := by
  have hx := L.walk_decode hX
  have hy := L.walk_decode hY
  rw [L.decode_code L.source_mem,L.decode_code L.sink_mem] at hx hy
  have he := h _ _ hx hy (by simpa only [LabeledDAG.read,List.filterMap_map] using hRead)
  have he' := congrArg (List.map L.code) he
  have hId : L.code ∘ L.decode = id := funext L.code_decode
  simpa only [List.map_map,hId,List.map_id] using he'

end ArcList
end ConvexLean.PathRepresentation

namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts PathRepresentation

def assembledArcList {H : ℕ} (n : ℕ) (tables : CutIndex H → Arrays)
    (hSide : ∀ i, (tables i).side = side i) (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side)
    (allowShort : Bool) (entry : ℕ → Port H → Option ℕ) :
    ArcList (assembledDAG n tables hSide hG allowShort entry) :=
  let R := (prepare n tables).out
  ⟨(assemble n allowShort R.1 R.2 entry).out,Iff.rfl⟩

end ConvexLean.CutSchedule.SparseCutRuns
