import ConvexLean.PolygonHalfEdgeSubdivision

/-! Remove the unique exterior orbit using a known exterior boundary dart.
Every remaining entry is still the actual row emitted by orbit extraction. -/

namespace ConvexLean.PolygonVisibility.HalfEdge

open Cost (Counted)
open scoped Topology
noncomputable section

variable {n m : ℕ} {P : Input n} {R : Set Point} {edges : Edges n m}

def interiorFaceRows (P : Input n) (edges : Edges n m) (exteriorDart : Dart m) : Counted (List (List (Dart m))) :=
  let result := extractFaceCycles P edges
  let kept := result.out.filter fun row => !row.contains exteriorDart
  ⟨kept,result.steps+16*result.out.flatten.length+8*result.out.length+8⟩

private theorem rows_length_le_darts {rows : List (List (Dart m))} (h : ∀ row ∈ rows, row ≠ []) :
    rows.length ≤ rows.flatten.length := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have hLen := List.length_pos_of_ne_nil (h row List.mem_cons_self)
    have hRec := ih (fun xs hx => h xs (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

private theorem rows_nodup_of_flatten_nodup {rows : List (List (Dart m))}
    (h : rows.flatten.Nodup) (hNotEmpty : ∀ row ∈ rows, row ≠ []) : rows.Nodup := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    obtain ⟨_,hRest,hDisjoint⟩ := List.nodup_append.mp h
    refine List.nodup_cons.mpr ⟨?_,ih hRest (fun x hx => hNotEmpty _ (List.mem_cons_of_mem _ hx))⟩
    intro hDup
    obtain ⟨d,ds,he⟩ := List.exists_cons_of_ne_nil (hNotEmpty row List.mem_cons_self)
    have hd : d ∈ row := he.symm ▸ List.mem_cons_self
    exact hDisjoint d hd d (List.mem_flatten.mpr ⟨row,hDup,hd⟩) rfl

theorem interiorFaceRows_verified (model : LoopRegion P R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (faces : List (InteriorBoundary P edges)) (outside : ExteriorBoundary model.sides edges)
    (hSubset : ∀ f ∈ faces, f.region ⊆ R)
    (hDisjoint : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ g → Disjoint (interior f.region) (interior g.region))
    (hCover : ∀ d : Dart m, d ∈ outside.darts ∨ ∃ f ∈ faces, d ∈ f.darts)
    (exteriorDart : Dart m) (hExterior : exteriorDart ∈ outside.darts)
    (hSeparate : ∀ f ∈ faces, exteriorDart ∉ f.darts) :
    let result := interiorFaceRows P edges exteriorDart
    result.out.Nodup ∧
      (∀ row ∈ result.out, row ∈ (extractFaceCycles P edges).out ∧ (row.map (source edges)).Nodup ∧
        ∃ f ∈ faces, CyclicRotation row f.darts) ∧
      (∀ f ∈ faces, ∃! row, row ∈ result.out ∧ CyclicRotation row f.darts) ∧
      result.out.flatten.length ≤ 2*m ∧ result.out.length ≤ 2*m ∧
      result.steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+264*m+24*n+56 := by
  let all := extractFaceCycles P edges
  let kept := interiorFaceRows P edges exteriorDart
  obtain ⟨hAll,hNonempty,hAllCost⟩ := extractFaceCycles_verified P edges
  obtain ⟨hIdentify,_,hExists⟩ := extracted_cycles_identify_subdivision P edges model hGP hX
    hNo hRight faces outside hSubset hDisjoint hCover
  have hAllNo := rows_nodup_of_flatten_nodup (hAll.nodup_iff.mpr (List.nodup_finRange _))
    (fun r hr => (hNonempty r hr).1)
  have hAllLen : all.out.flatten.length = 2*m := hAll.length_eq.trans List.length_finRange
  have hRowsCount : all.out.length ≤ 2*m := (rows_length_le_darts (fun r hr => (hNonempty r hr).1)).trans hAllLen.le
  have hFilter (row : List (Dart m)) : row ∈ kept.out ↔ row ∈ all.out ∧ exteriorDart ∉ row := by
    change row ∈ all.out.filter (fun row => !row.contains exteriorDart) ↔ _
    simp
  have hSublist : kept.out.Sublist all.out := List.filter_sublist
  refine ⟨hAllNo.sublist hSublist,?_,?_,?_,hSublist.length_le.trans hRowsCount,?_⟩
  · intro row hr
    have ⟨hR,hOutside⟩ := (hFilter row).mp hr
    obtain ⟨hSimple,hKind⟩ := hIdentify row hR
    exact ⟨hR,hSimple,hKind.resolve_left (fun h => hOutside ((h.mem_iff exteriorDart).mpr hExterior))⟩
  · intro f hf
    obtain ⟨row,⟨hr,hKind⟩,hUnique⟩ := hExists f hf
    have hKeep : row ∈ kept.out := (hFilter row).mpr ⟨hr,fun h => hSeparate f hf ((hKind.mem_iff _).mp h)⟩
    exact ⟨row,⟨hKeep,hKind⟩,fun r hr => hUnique r ⟨((hFilter r).mp hr.1).1,hr.2⟩⟩
  · exact hSublist.flatten.length_le.trans hAllLen.le
  · change all.steps+16*all.out.flatten.length+8*all.out.length+8 ≤ _
    change all.steps ≤ _ at hAllCost
    omega

end

end ConvexLean.PolygonVisibility.HalfEdge
