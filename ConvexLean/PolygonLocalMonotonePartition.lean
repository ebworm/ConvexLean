import ConvexLean.PolygonLocalMonotoneAssembly

/-! A finite closed cell cover with pairwise disjoint interiors supplies the
partition consumed by the monotone triangle assembly. -/

namespace ConvexLean.PolygonVisibility

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def localPieceUnion : List (LocalMonotoneLoop n × Set Point) → Set Point
  | [] => ∅
  | (_,A) :: rest => A ∪ localPieceUnion rest

theorem mem_localPieceUnion {cells : List (LocalMonotoneLoop n × Set Point)} {x : Point} :
    x ∈ localPieceUnion cells ↔ ∃ cell ∈ cells, x ∈ cell.2 := by
  induction cells with
  | nil => simp [localPieceUnion]
  | cons cell cells ih =>
    rw [localPieceUnion,Set.mem_union,ih]
    constructor
    · rintro (h | ⟨c,hc,h⟩)
      · exact ⟨cell,List.mem_cons_self,h⟩
      · exact ⟨c,List.mem_cons_of_mem _ hc,h⟩
    · rintro ⟨c,hc,h⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl h
      · exact Or.inr ⟨c,hc,h⟩

private theorem open_meets_compl_pieceUnion (cells : List (LocalMonotoneLoop n × Set Point))
    (hClosed : ∀ c ∈ cells, IsClosed c.2) {U : Set Point} (hOpen : IsOpen U) (hNonempty : U.Nonempty)
    (hDisjoint : ∀ c ∈ cells, Disjoint U (interior c.2)) : (U \ localPieceUnion cells).Nonempty := by
  induction cells generalizing U with
  | nil => simpa [localPieceUnion] using hNonempty
  | cons cell cells ih =>
    have hOutside : (U \ cell.2).Nonempty := by
      by_contra h
      have hSubset : U ⊆ cell.2 := by
        intro x hx
        by_contra hx'
        exact h ⟨x,hx,hx'⟩
      obtain ⟨x,hx⟩ := hNonempty
      exact Set.disjoint_left.mp (hDisjoint cell List.mem_cons_self) hx (interior_maximal hSubset hOpen hx)
    have hOpen' := hOpen.sdiff (hClosed cell List.mem_cons_self)
    have hDisjoint' (c : LocalMonotoneLoop n × Set Point) (hc : c ∈ cells) :
        Disjoint (U \ cell.2) (interior c.2) :=
      (hDisjoint c (List.mem_cons_of_mem _ hc)).mono_left Set.sdiff_subset
    obtain ⟨x,⟨hx,hxCell⟩,hxRest⟩ := ih (fun c hc => hClosed c (List.mem_cons_of_mem _ hc)) hOpen' hOutside hDisjoint'
    exact ⟨x,hx,fun h => h.elim hxCell hxRest⟩

theorem disjoint_interior_localPieceUnion (cells : List (LocalMonotoneLoop n × Set Point)) (A : Set Point)
    (hClosed : ∀ c ∈ cells, IsClosed c.2) (hDisjoint : ∀ c ∈ cells, Disjoint (interior A) (interior c.2)) :
    Disjoint (interior A) (interior (localPieceUnion cells)) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  let U := interior A ∩ interior (localPieceUnion cells)
  have hU : IsOpen U := isOpen_interior.inter isOpen_interior
  have hNonempty : U.Nonempty := ⟨x,hx,hx'⟩
  have hApart (c : LocalMonotoneLoop n × Set Point) (hc : c ∈ cells) : Disjoint U (interior c.2) :=
    (hDisjoint c hc).mono_left Set.inter_subset_left
  obtain ⟨y,⟨_,hy⟩,hOutside⟩ := open_meets_compl_pieceUnion cells hClosed hU hNonempty hApart
  exact hOutside (interior_subset hy)

theorem LocalMonotonePartition.of_closed_cell_cover (cells : List (LocalMonotoneLoop n × Set Point))
    (hPiece : ∀ c ∈ cells, c.1.Certified P c.2)
    (hDisjoint : cells.Pairwise fun a b => Disjoint (interior a.2) (interior b.2))
    (hCover : localPieceUnion cells = R) : LocalMonotonePartition P (cells.map Prod.fst) R := by
  rw [← hCover]
  clear hCover
  induction cells with
  | nil => exact .nil
  | cons c cells ih =>
    have hTail (d : LocalMonotoneLoop n × Set Point) (hd : d ∈ cells) := hPiece d (List.mem_cons_of_mem _ hd)
    obtain ⟨hApart,hPair⟩ := List.pairwise_cons.mp hDisjoint
    have hClosed (d : LocalMonotoneLoop n × Set Point) (hd : d ∈ cells) : IsClosed d.2 := by
      obtain ⟨model,_,_⟩ := hTail d hd
      exact model.sides.closed
    exact .cons (hPiece c List.mem_cons_self) (ih hTail hPair) (disjoint_interior_localPieceUnion cells c.2 hClosed hApart)

end

end ConvexLean.PolygonVisibility
