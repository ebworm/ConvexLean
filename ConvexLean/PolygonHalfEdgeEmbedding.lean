import ConvexLean.PolygonHalfEdgePlanar
import ConvexLean.PathRepresentation
import ConvexLean.ProjectionTriangle

namespace ConvexLean.PolygonVisibility.HalfEdge

open PathRepresentation (Walk)
open Cost (Counted)

noncomputable section

variable {n m : Nat}

def EdgeBetween (edges : Edges n m) (a b : Fin n) : Prop := (a,b) ∈ edges.toList ∨ (b,a) ∈ edges.toList

theorem endpoints_adjacent (edges : Edges n m) (d : Dart m) :
    EdgeBetween edges (source edges d) (destination edges d) := by
  have hBound := d.isLt
  by_cases h : d.val < m
  · left
    change ((endpoints edges d).1,(endpoints edges d).2) ∈ edges.toList
    rw [endpoints,dite_eq_left h,Prod.mk.eta]
    exact List.mem_iff_getElem.mpr ⟨d.val,by simpa using h,by simp⟩
  · right
    change ((endpoints edges d).2,(endpoints edges d).1) ∈ edges.toList
    rw [endpoints,dite_eq_right h]
    have hi : d.val-m < m := by omega
    exact List.mem_iff_getElem.mpr ⟨d.val-m,by simpa using hi,by simp⟩

theorem endpoints_distinct (P : Input n) (edges : Edges n m)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) (d : Dart m) :
    source edges d ≠ destination edges d := by
  intro he
  rcases endpoints_adjacent edges d with h | h
  · exact (hRight _ h).ne (congrArg (fun i => (P.pt i).1) he)
  · exact (hRight _ h).ne (congrArg (fun i => (P.pt i).1) he.symm)

private theorem edge_read_injective (edges : Edges n m) (h : edges.toList.Nodup) : Function.Injective edges.get := by
  intro i j he
  have hi : i.val < edges.toList.length := by simp
  have hj : j.val < edges.toList.length := by simp
  have he' : edges.toList[i.val] = edges.toList[j.val] := by
    change edges[i.val] = edges[j.val] at he
    simpa only [Vector.getElem_toList] using he
  exact Fin.ext (h.getElem_inj_iff.mp he')

theorem endpoints_injective (P : Input n) (edges : Edges n m) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) : Function.Injective (endpoints edges) := by
  have hAt (i : Fin m) : (P.pt (edges.get i).1).1 < (P.pt (edges.get i).2).1 :=
    hRight _ (List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp [Vector.get]⟩)
  intro d e he
  have hD := d.isLt
  have hE := e.isLt
  by_cases hd : d.val < m <;> by_cases he' : e.val < m
  · rw [endpoints,dite_eq_left hd,endpoints,dite_eq_left he'] at he
    apply Fin.ext
    exact congrArg (fun i : Fin m => i.val)
      (edge_read_injective edges hNo (a₁ := ⟨d.val,hd⟩) (a₂ := ⟨e.val,he'⟩) he)
  · rw [endpoints,dite_eq_left hd,endpoints,dite_eq_right he'] at he
    have hPos := hAt ⟨d.val,hd⟩
    have hReverse := hAt ⟨e.val-m,by omega⟩
    change (P.pt edges[d.val].1).1 < (P.pt edges[d.val].2).1 at hPos
    rw [he] at hPos
    exact (hPos.not_gt hReverse).elim
  · rw [endpoints,dite_eq_right hd,endpoints,dite_eq_left he'] at he
    have hPos := hAt ⟨e.val,he'⟩
    have hReverse := hAt ⟨d.val-m,by omega⟩
    change (P.pt edges[e.val].1).1 < (P.pt edges[e.val].2).1 at hPos
    rw [← he] at hPos
    exact (hPos.not_gt hReverse).elim
  · rw [endpoints,dite_eq_right hd,endpoints,dite_eq_right he'] at he
    have he'' := congrArg Prod.swap he
    simp only [Prod.swap_swap] at he''
    have hEq := congrArg Fin.val (edge_read_injective edges hNo
      (a₁ := ⟨d.val-m,by omega⟩) (a₂ := ⟨e.val-m,by omega⟩) he'')
    apply Fin.ext
    change d.val-m = e.val-m at hEq
    omega

theorem dartKey_ne_at_source (P : Input n) (edges : Edges n m) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (hX : Function.Injective fun i => (P.pt i).1) (hGP : Projection.GeneralPosition P)
    {a b : Dart m} (hNe : a ≠ b) (hSource : source edges a = source edges b) :
    dartKey P edges a ≠ dartKey P edges b := by
  intro hKey
  have hA := endpoints_distinct P edges hRight a
  have hB := endpoints_distinct P edges hRight b
  have hDiff : destination edges a ≠ destination edges b :=
    fun h => hNe (endpoints_injective P edges hNo hRight (Prod.ext hSource h))
  have hxA : (P.pt (destination edges a)).1 ≠ (P.pt (source edges a)).1 := fun he => hA (hX he).symm
  have hxB : (P.pt (destination edges b)).1 ≠ (P.pt (source edges a)).1 := fun he => hB (hSource.symm.trans (hX he).symm)
  have hs := (Directions.same_direction_iff.mp hKey).2
  change slope (P.pt (source edges a)) (P.pt (destination edges a)) =
    slope (P.pt (source edges b)) (P.pt (destination edges b)) at hs
  rw [← hSource] at hs
  unfold slope at hs
  rw [div_eq_div_iff (sub_ne_zero.mpr hxA) (sub_ne_zero.mpr hxB)] at hs
  apply hGP (source edges a) (destination edges a) (destination edges b) hA (fun he => hB (hSource.symm.trans he)) hDiff
  unfold orient
  linear_combination -hs

theorem polarRows_strict (P : Input n) (edges : Edges n m) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (hX : Function.Injective fun i => (P.pt i).1) (hGP : Projection.GeneralPosition P) (u : Fin n) :
    ((polarRows P edges).out[u.val]'(by simp [polarRows])).Pairwise
      (fun a b => dartKey P edges a < dartKey P edges b) := by
  let row := (polarRows P edges).out[u.val]'(by simp [polarRows])
  have hRowNodup : row.Nodup := by
    dsimp only [row]
    rw [polarRows_row]
    exact ((Cost.sort_perm _ _ _).nodup_iff.mpr (List.nodup_finRange _)).filter _
  have hOrder := polarRows_sorted P edges u
  have hBoth := List.pairwise_and_iff.mpr ⟨hOrder,List.nodup_iff_pairwise_ne.mp hRowNodup⟩
  apply hBoth.imp_of_mem
  intro a b ha hb ⟨hLe,hNe⟩
  have hA := (polarRows_members P edges u a).mp ha
  have hB := (polarRows_members P edges u b).mp hb
  exact hLe.lt_of_ne (dartKey_ne_at_source P edges hNo hRight hX hGP hNe (hA.trans hB.symm))

theorem closed_darts_give_edge_walk (P : Input n) (edges : Edges n m)
    {start stop : Dart m} {trail : List (Dart m)} (h : Follows (faceNext P edges).out.get start trail stop) :
    Walk (EdgeBetween edges) (source edges start) (source edges stop) (trail.map (destination edges)) := by
  induction trail generalizing start with
  | nil =>
    have hSame : stop = start := h
    subst stop
    exact .nil _
  | cons a rest ih =>
    have hStart : a = start := h.1
    subst start
    have hLink := (faceNext_local_rotation P edges a).2
    exact .cons (endpoints_adjacent edges a) (hLink ▸ ih h.2)

theorem extracted_face_cycles_are_closed_walks (P : Input n) (edges : Edges n m)
    (trail : List (Dart m)) (h : trail ∈ (extractFaceCycles P edges).out) :
    ∃ start, trail.head? = some start ∧
      Walk (EdgeBetween edges) (source edges start) (source edges start) (trail.map (destination edges)) := by
  obtain ⟨hNonempty,s,hFollow⟩ := (extractFaceCycles_verified P edges).2.1 trail h
  cases trail with
  | nil => exact (hNonempty rfl).elim
  | cons a rest =>
    exact ⟨s,congrArg some hFollow.1,closed_darts_give_edge_walk P edges hFollow⟩

end
end ConvexLean.PolygonVisibility.HalfEdge
