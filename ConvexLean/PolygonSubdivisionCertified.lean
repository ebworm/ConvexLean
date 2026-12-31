import ConvexLean.PolygonSubdivisionGeometry

/-! Strict noncrossing chords certify a polygon subdivision with global vertex labels. -/
namespace ConvexLean.PolygonVisibility.PolygonSubdivision

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private def originalLoop (n : ℕ) : PolygonLoop n :=
  ⟨List.ofFn (id : Fin n → Fin n),List.nodup_ofFn.mpr Function.injective_id⟩

private theorem originalLoop_size : (originalLoop n).size = n := List.length_ofFn

private theorem originalLoop_label (i : Fin (originalLoop n).size) :
    (originalLoop n).index.get i = Fin.cast originalLoop_size i := by
  rw [(originalLoop n).index_get]
  simp only [originalLoop,List.getElem_ofFn,id_eq]
  rfl

def Face.original (model : LoopRegion P R) (hSize : 3 ≤ n) : Face P where
  loop := originalLoop n
  length := originalLoop_size.symm ▸ hSize
  region := R
  model := model.transport originalLoop_size.symm fun i => by
    change P.pt i = P.pt ((originalLoop n).index.get (Fin.cast originalLoop_size.symm i))
    rw [originalLoop_label]
    rfl

theorem Face.original_edges (model : LoopRegion P R) (hSize : 3 ≤ n) :
    (Face.original model hSize).edges = model.sides.sides := by
  let f := Face.original model hSize
  have hRead (i : Fin f.loop.size) : f.loop.index.get i = Fin.cast originalLoop_size i := originalLoop_label i
  have hOrder (i : Fin f.loop.size) :
      f.loop.index.get (f.model.boundary.next i) = model.boundary.next (f.loop.index.get i) := by
    simp only [hRead,congrFun model.order,congrFun f.model.order]
    apply Fin.ext
    change (i.val+1) % f.loop.size = (i.val+1) % n
    exact congrArg (fun k => (i.val+1) % k) originalLoop_size
  ext d
  change d ∈ f.edges ↔ _
  rw [f.mem_edges]
  constructor
  · rintro ⟨i,rfl⟩
    rw [hOrder]
    exact model.boundary.outgoing _
  · intro hd
    rcases model.boundary.incident d.1 d hd (Or.inl rfl) with h | h
    · exact (model.sides.distinctEndpoints _ (model.boundary.incoming d.1)
        (congrArg Prod.fst h).symm).elim
    · let i : Fin f.loop.size := Fin.cast originalLoop_size.symm d.1
      have hi : f.loop.index.get i = d.1 := (hRead i).trans (Fin.ext rfl)
      exact ⟨i,by rwa [hOrder,hi]⟩

theorem initial_certificate (model : LoopRegion P R) (hSize : 3 ≤ n) :
    Certificate model.sides [] [Face.original model hSize] := by
  let f := Face.original model hSize
  refine ⟨?_,by simp,?_,by simp,rfl⟩
  · ext z
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨g,hg,hz⟩
      have h : g = f := List.mem_singleton.mp hg
      subst g
      exact hz
    · intro hz
      exact ⟨f,List.mem_singleton.mpr rfl,hz⟩
  · intro d
    simp [Face.original_edges]

theorem certify_noncrossing_subdivision (model : LoopRegion P R) (hSize : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (cuts : List (DirectedEdge n))
    (hStrict : ∀ e ∈ cuts, e.1 ≠ e.2 ∧ openEdge P e ⊆ interior R)
    (hNoCross : cuts.Pairwise fun e d => Disjoint (openEdge P e) (openEdge P d)) :
    ∃ faces, Certificate model.sides cuts faces := by
  induction cuts with
  | nil => exact ⟨_,initial_certificate model hSize⟩
  | cons e cuts ih =>
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp hNoCross
    obtain ⟨faces,hFaces⟩ := ih (fun d hd => hStrict d (List.mem_cons_of_mem _ hd)) hTail
    obtain ⟨hNe,hInside⟩ := hStrict e List.mem_cons_self
    exact hFaces.insert_chord hGP hX hNe hInside hHead

end
end ConvexLean.PolygonVisibility.PolygonSubdivision
