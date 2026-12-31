import ConvexLean.PolygonHalfEdgeSubdivision
import ConvexLean.PolygonLocalMonotoneAssembly
import ConvexLean.PolygonLoopCyclicLocalTransport

/-! Convert a computed interior dart orbit to its own compact cyclic polygon
model. The model is transported from the corresponding geometric cell. -/

namespace ConvexLean.PolygonVisibility.HalfEdge

noncomputable section

variable {n m : ℕ} {P : Input n} {edges : Edges n m}

private theorem Follows.chain_append_stop {k : ℕ} {next : Fin k → Fin k}
    {start stop : Fin k} {row : List (Fin k)} (h : Follows next start row stop) :
    (row ++ [stop]).IsChain (fun a b => next a = b) := by
  induction row generalizing start with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_cons_cons.mpr ⟨h.2.symm,by simp⟩
    | cons b rest => exact List.isChain_cons_cons.mpr ⟨h.2.1.symm,ih h.2⟩

private theorem Follows.getElem_rotate {k : ℕ} {next : Fin k → Fin k}
    {start : Fin k} {row : List (Fin k)} (h : Follows next start row start)
    (i : Fin row.length) : next row[i.val] = row[(finRotate _ i).val] := by
  cases row with
  | nil => exact Fin.elim0 i
  | cons a tail =>
    have hStart : a = start := h.1
    subst start
    have hi : i.val+1 < ((a :: tail) ++ [a]).length := by
      simp only [List.length_append,List.length_singleton]
      exact Nat.add_lt_add_right i.isLt _
    have hStep := List.isChain_iff_getElem.mp h.chain_append_stop i.val hi
    rw [List.getElem_append_left i.isLt] at hStep
    by_cases hIn : i.val+1 < (a :: tail).length
    · have hRot : (finRotate _ i).val = i.val+1 := by rw [PolygonWinding.rotate_val,Nat.mod_eq_of_lt hIn]
      simpa only [hRot,List.getElem_append_left hIn] using hStep
    · have hLen : i.val+1 = (a :: tail).length := by have h := i.isLt; omega
      have hRot : (finRotate _ i).val = 0 := by rw [PolygonWinding.rotate_val,hLen,Nat.mod_self]
      rw [List.getElem_append_right (by omega)] at hStep
      simpa only [hLen,Nat.sub_self,List.getElem_cons_zero,hRot] using hStep

def loopOfDartRow (edges : Edges n m) (row : List (Dart m)) (hNo : (row.map (source edges)).Nodup) :
    PolygonLoop n := ⟨row.map (source edges),hNo⟩

theorem extracted_row_local_monotone (f : InteriorBoundary P edges) (hSize : 3 ≤ f.size)
    {row : List (Dart m)} (hr : row ∈ (extractFaceCycles P edges).out) (hRot : CyclicRotation row f.darts)
    (hNo : (row.map (source edges)).Nodup)
    (hNoSplit : ∀ i, monotoneVertexKind (P.onEmbedding f.labels) f.model.boundary.next i ≠ .split)
    (hNoMerge : ∀ i, monotoneVertexKind (P.onEmbedding f.labels) f.model.boundary.next i ≠ .merge) :
    ∃ hMin : 3 ≤ (loopOfDartRow edges row hNo).size,
      (LocalMonotoneLoop.mk (loopOfDartRow edges row hNo) hMin).Certified P f.region := by
  classical
  let L := loopOfDartRow edges row hNo
  have hLen : L.size = row.length := by simp [L,loopOfDartRow,PolygonLoop.size]
  obtain ⟨hNonempty,start,hRead⟩ := (extractFaceCycles_verified P edges).2.1 row hr
  have hLabel (i : Fin row.length) : ∃ j : Fin f.size,
      endpoints edges row[i.val] = (f.labels j,f.labels (f.model.boundary.next j)) :=
    f.onBoundary _ ((hRot.mem_iff _).mp (List.getElem_mem i.isLt))
  let label (i : Fin row.length) : Fin f.size := (hLabel i).choose
  have hEdge (i : Fin row.length) :
      endpoints edges row[i.val] = (f.labels (label i),f.labels (f.model.boundary.next (label i))) :=
    (hLabel i).choose_spec
  have hFrom (i : Fin row.length) : source edges row[i.val] = f.labels (label i) := congrArg Prod.fst (hEdge i)
  have hTo (i : Fin row.length) : destination edges row[i.val] = f.labels (f.model.boundary.next (label i)) :=
    congrArg Prod.snd (hEdge i)
  have hLabelInj : Function.Injective label := by
    intro i j hij
    apply Fin.ext
    have hi : i.val < (row.map (source edges)).length := by simpa using i.isLt
    have hj : j.val < (row.map (source edges)).length := by simpa using j.isLt
    exact hNo.eq_of_getElem_eq hi hj (by rw [List.getElem_map,List.getElem_map,hFrom i,hFrom j,hij])
  have hNext (i : Fin row.length) : label (finRotate _ i) = f.model.boundary.next (label i) := by
    apply f.labels.injective
    rw [← hFrom,← hTo,← hRead.getElem_rotate i]
    exact (faceNext_local_rotation P edges row[i.val]).2
  have hk : 0 < row.length := List.length_pos_of_ne_nil hNonempty
  let i0 : Fin row.length := ⟨0,hk⟩
  have hCycle := f.model.boundary_isCycle (by omega)
  have hMove (j : Fin f.size) : f.model.boundary.next j ≠ j := (f.model.sides.distinctEndpoints _ (f.model.boundary.outgoing j)).symm
  have hReach (i : ℕ) : ∃ j, label j = (f.model.boundary.next^i) (label i0) := by
    induction i with
    | zero => exact ⟨i0,by simp⟩
    | succ i ih =>
      obtain ⟨j,hj⟩ := ih
      exact ⟨finRotate _ j,by rw [hNext,hj,pow_succ',Equiv.Perm.mul_apply]⟩
  have hLabelSurj : Function.Surjective label := by
    intro j
    obtain ⟨i,hi⟩ := hCycle.exists_pow_eq (hMove (label i0)) (hMove j)
    obtain ⟨k,hk⟩ := hReach i
    exact ⟨k,hk.trans hi⟩
  let base := Equiv.ofBijective label ⟨hLabelInj,hLabelSurj⟩
  let equiv : Fin L.size ≃ Fin f.size := (finCongr hLen).trans base
  have hSize' : L.size = f.size := by simpa only [Fintype.card_fin] using Fintype.card_congr equiv
  have hCoord (i : Fin L.size) : (L.localInput P).pt i = (P.onEmbedding f.labels).pt (equiv i) := by
    change P.pt (L.index.get i) = P.pt (f.labels (equiv i))
    rw [L.index_get]
    change P.pt (row.map (source edges))[i.val] = _
    rw [List.getElem_map]
    exact congrArg P.pt (hFrom (Fin.cast hLen i))
  have hCommute (i : Fin L.size) : equiv (finRotate _ i) = f.model.boundary.next (equiv i) := by
    change label (Fin.cast hLen (finRotate _ i)) = f.model.boundary.next (label (Fin.cast hLen i))
    exact (congrArg label (Fin.ext (by simp only [Fin.val_cast,PolygonWinding.rotate_val,hLen]))).trans (hNext (Fin.cast hLen i))
  let model := f.model.alongCyclicEquiv equiv hCoord hCommute
  refine ⟨hSize'.symm ▸ hSize,model,?_,?_⟩
  · intro v
    rw [f.model.eventKind_alongCyclicEquiv equiv hCoord hCommute]
    exact hNoSplit _
  · intro v
    rw [f.model.eventKind_alongCyclicEquiv equiv hCoord hCommute]
    exact hNoMerge _

end

end ConvexLean.PolygonVisibility.HalfEdge
