import ConvexLean.PolygonSubdivisionCertified
import ConvexLean.PolygonHalfEdgeSubdivision

/-! Represent geometric boundary cycles by darts of the physical edge vector. -/
namespace ConvexLean.PolygonVisibility.HalfEdge

open ParentJournal (advance)
open PolygonSubdivision (Face DirectedEdge)

noncomputable section

variable {n m k : ℕ} {P : Input n} {R : Set Point} {edges : Edges n m}

theorem has_dart_iff_edge_between (edges : Edges n m) (e : DirectedEdge n) :
    (∃ d, endpoints edges d = e) ↔ EdgeBetween edges e.1 e.2 := by
  constructor
  · rintro ⟨d,rfl⟩
    exact endpoints_adjacent edges d
  · intro h
    have findForward {e : DirectedEdge n} (h : e ∈ edges.toList) : ∃ d, endpoints edges d = e := by
      obtain ⟨i,hi,hExact⟩ := List.mem_iff_getElem.mp h
      have hI : i < m := by simpa using hi
      let d : Dart m := ⟨i,by omega⟩
      refine ⟨d,?_⟩
      simpa only [endpoints,d,dite_eq_left hI,Vector.getElem_toList] using hExact
    rcases h with h | h
    · exact findForward h
    · obtain ⟨d,h⟩ := findForward h
      exact ⟨reverse d,by rw [endpoints_reverse,h]; rfl⟩

private theorem clockwisePairs_ofFn (slot : Fin k → Dart m) {a b : Dart m}
    (h : (b,a) ∈ clockwisePairs (List.ofFn slot)) :
    ∃ i : Fin k, a = slot i ∧ b = slot (finRotate _ i) := by
  obtain ⟨j,hA,hB⟩ := (clockwisePairs_cyclic _ _ _).mp h
  have hLen : (List.ofFn slot).length = k := List.length_ofFn
  let i := Fin.cast hLen j
  have hi : i.val < k := i.isLt
  refine ⟨i,?_,?_⟩
  · rw [List.getElem_ofFn] at hA
    exact hA.symm
  · have hDropLen : ((List.ofFn slot).drop 1).length = k-1 := by simp
    have hValid : j.val < ((List.ofFn slot).drop 1 ++ (List.ofFn slot).take 1).length := by
      simp only [List.length_append,hDropLen,List.length_take,hLen]
      change i.val < k - 1 + min 1 k
      omega
    change ((List.ofFn slot).drop 1 ++ (List.ofFn slot).take 1)[j.val]'hValid = b at hB
    by_cases hNext : i.val+1 < k
    · have hDrop : j.val < ((List.ofFn slot).drop 1).length := by
        rw [hDropLen]
        change i.val < k-1
        omega
      rw [List.getElem_append_left hDrop,List.getElem_drop,List.getElem_ofFn] at hB
      rw [← hB]
      congr 1
      apply Fin.ext
      rw [PolygonWinding.rotate_val,Nat.mod_eq_of_lt hNext]
      change 1+i.val = i.val+1
      omega
    · have hDrop : ((List.ofFn slot).drop 1).length ≤ j.val := by
        rw [hDropLen]
        change k-1 ≤ i.val
        omega
      have hStart : j.val-((List.ofFn slot).drop 1).length = 0 := by
        rw [hDropLen]
        change i.val-(k-1) = 0
        omega
      rw [List.getElem_append_right hDrop,List.getElem_take,List.getElem_ofFn] at hB
      rw [← hB]
      congr 1
      apply Fin.ext
      change j.val-((List.ofFn slot).drop 1).length = (finRotate k i).val
      rw [PolygonWinding.rotate_val,hStart,show i.val+1 = k by omega,Nat.mod_self]

private structure CyclicRow (edges : Edges n m) (labels : Fin k → Fin n) where
  darts : List (Dart m)
  nonempty : darts ≠ []
  simple : (darts.map (source edges)).Nodup
  joined : ∀ a b, (b,a) ∈ clockwisePairs darts → destination edges a = source edges b
  onRow : ∀ d, d ∈ darts ↔ ∃ i : Fin k, endpoints edges d = (labels i,labels (finRotate _ i))

private def cyclicRow (edges : Edges n m) (labels : Fin k → Fin n)
    (hNonzero : 0 < k) (hSimple : Function.Injective labels)
    (hInjective : Function.Injective (endpoints edges))
    (hAvailable : ∀ i, ∃ d, endpoints edges d = (labels i,labels (finRotate _ i))) :
    CyclicRow edges labels := by
  classical
  let slot := fun i => (hAvailable i).choose
  have hSlot (i) : endpoints edges (slot i) = (labels i,labels (finRotate _ i)) := (hAvailable i).choose_spec
  let row := List.ofFn slot
  have hNonempty : row ≠ [] := by
    intro h
    have hLen := congrArg List.length h
    simp [row] at hLen
    omega
  have hSources : row.map (source edges) = List.ofFn labels := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact congrArg Prod.fst (hSlot i)
  refine ⟨row,hNonempty,hSources.symm ▸ List.nodup_ofFn.mpr hSimple,?_,?_⟩
  · intro a b h
    obtain ⟨i,rfl,rfl⟩ := clockwisePairs_ofFn slot h
    simp only [destination,source,hSlot]
  · intro d
    constructor
    · intro hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      exact ⟨i,hSlot i⟩
    · rintro ⟨i,hi⟩
      have he := hInjective (hi.trans (hSlot i).symm)
      subst d
      exact List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem face_next (f : Face P) (i : Fin f.loop.size) : finRotate _ i = f.model.boundary.next i := by
  apply Fin.ext
  rw [PolygonWinding.rotate_val,congrFun f.model.order i]
  rfl

private def faceRow (f : Face P) (edges : Edges n m) (hInjective : Function.Injective (endpoints edges))
    (hAvailable : ∀ e ∈ f.edges, ∃ d, endpoints edges d = e) : CyclicRow edges f.loop.index.get :=
  cyclicRow edges f.loop.index.get (lt_of_lt_of_le (by decide : 0 < 3) f.length) f.loop.index_injective
    hInjective fun i => hAvailable _ (f.mem_edges.mpr ⟨i,by rw [face_next]⟩)

def InteriorBoundary.ofFace (f : Face P) (edges : Edges n m)
    (hInjective : Function.Injective (endpoints edges))
    (hAvailable : ∀ e ∈ f.edges, ∃ d, endpoints edges d = e) : InteriorBoundary P edges where
  size := f.loop.size
  labels := ⟨f.loop.index.get,f.loop.index_injective⟩
  region := f.region
  model := f.model
  darts := (faceRow f edges hInjective hAvailable).darts
  nonempty := (faceRow f edges hInjective hAvailable).nonempty
  simple := (faceRow f edges hInjective hAvailable).simple
  onBoundary := fun d hd => by
    change ∃ i : Fin f.loop.size, endpoints edges d =
      (f.loop.index.get i,f.loop.index.get (f.model.boundary.next i))
    simpa only [face_next] using ((faceRow f edges hInjective hAvailable).onRow d).mp hd
  joined := (faceRow f edges hInjective hAvailable).joined

theorem InteriorBoundary.mem_ofFace (f : Face P) (edges : Edges n m)
    (hInjective : Function.Injective (endpoints edges))
    (hAvailable : ∀ e ∈ f.edges, ∃ d, endpoints edges d = e) (d : Dart m) :
    d ∈ (ofFace f edges hInjective hAvailable).darts ↔ endpoints edges d ∈ f.edges := by
  change d ∈ (faceRow f edges hInjective hAvailable).darts ↔ _
  rw [(faceRow f edges hInjective hAvailable).onRow,f.mem_edges]
  simp only [face_next]

private theorem reverse_cycle_next (model : LoopRegion P R) (i : Fin n) :
    model.boundary.next (finRotate n i).rev = i.rev := by
  have hi := i.isLt
  apply Fin.ext
  rw [congrFun model.order]
  change (((finRotate n i).rev).val+1) % n = i.rev.val
  rw [Fin.val_rev,Fin.val_rev,PolygonWinding.rotate_val]
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show i.val+1 = n by omega,Nat.mod_self,show n-(0+1)+1 = n by omega,Nat.mod_self,Nat.sub_self]

private def exteriorRow (model : LoopRegion P R) (edges : Edges n m) (hSize : 0 < n)
    (hInjective : Function.Injective (endpoints edges))
    (hAvailable : ∀ e ∈ model.sides.sides, ∃ d, endpoints edges d = e.swap) :
    CyclicRow edges (Fin.rev : Fin n → Fin n) :=
  cyclicRow edges Fin.rev hSize (fun _ _ h => Fin.rev_inj.mp h) hInjective fun i => by
    obtain ⟨d,hd⟩ := hAvailable _ (model.boundary.outgoing (finRotate n i).rev)
    exact ⟨d,by rw [hd,reverse_cycle_next model i]; rfl⟩

def ExteriorBoundary.ofLoopRegion (model : LoopRegion P R) (edges : Edges n m) (hSize : 0 < n)
    (hInjective : Function.Injective (endpoints edges))
    (hAvailable : ∀ e ∈ model.sides.sides, ∃ d, endpoints edges d = e.swap) :
    ExteriorBoundary model.sides edges where
  darts := (exteriorRow model edges hSize hInjective hAvailable).darts
  nonempty := (exteriorRow model edges hSize hInjective hAvailable).nonempty
  simple := (exteriorRow model edges hSize hInjective hAvailable).simple
  reversed := fun d hd => by
    obtain ⟨i,hi⟩ := ((exteriorRow model edges hSize hInjective hAvailable).onRow d).mp hd
    change (endpoints edges d).swap ∈ model.sides.sides
    rw [hi]
    simpa only [Prod.swap,reverse_cycle_next model i] using model.boundary.outgoing (finRotate n i).rev
  joined := (exteriorRow model edges hSize hInjective hAvailable).joined

theorem ExteriorBoundary.mem_ofLoopRegion (model : LoopRegion P R) (edges : Edges n m) (hSize : 0 < n)
    (hInjective : Function.Injective (endpoints edges))
    (hAvailable : ∀ e ∈ model.sides.sides, ∃ d, endpoints edges d = e.swap) (d : Dart m) :
    d ∈ (ofLoopRegion model edges hSize hInjective hAvailable).darts ↔
      (endpoints edges d).swap ∈ model.sides.sides := by
  constructor
  · exact (ofLoopRegion model edges hSize hInjective hAvailable).reversed d
  · intro hd
    change d ∈ (exteriorRow model edges hSize hInjective hAvailable).darts
    apply ((exteriorRow model edges hSize hInjective hAvailable).onRow d).mpr
    let e := endpoints edges d
    have hNext : e.swap = (e.2,model.boundary.next e.2) := by
      rcases model.boundary.incident e.2 e.swap hd (Or.inl rfl) with h | h
      · exact (model.sides.distinctEndpoints _ (model.boundary.incoming e.2)
          (congrArg Prod.fst h).symm).elim
      · exact h
    let i := e.1.rev
    have hi : i.rev = e.1 := Fin.rev_rev _
    have hj : (finRotate n i).rev = e.2 := model.boundary.next.injective
      ((reverse_cycle_next model i).trans (hi.trans (congrArg Prod.snd hNext)))
    exact ⟨i,Prod.ext hi.symm hj.symm⟩

end
end ConvexLean.PolygonVisibility.HalfEdge
