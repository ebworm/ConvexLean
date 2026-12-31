import ConvexLean.PolygonFunnelKineticLocal
import ConvexLean.PolygonFunnelVertexHop

/-! Distinct nonvertex visibility events on the whole boundary are
charged injectively to directed visible pairs. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology
open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem visible_of_single_arc {a b : Fin n}
    (h : Walk (fun u v => Sees R (P.pt u) (P.pt v)) a b [b]) :
    Sees R (P.pt a) (P.pt b) := by
  cases h with | cons hEdge _ => exact hEdge

def RootPaths.BoundaryVisibilityEvent {v : Fin n} (_F : RootPaths P R v) (x : Point) : Prop :=
  x ∉ Set.range P.pt ∧ x ∈ frontier R ∧ Sees R (P.pt v) x ∧
    ¬ (∀ᶠ y in 𝓝 x, Sees R x y → Sees R (P.pt v) y)

/-- Each distinct actual nonvertex visibility event has one outgoing
window of its fixed target, so all such events total at most 2m. -/
theorem boundaryVisibilityEvents_budget (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (trees : ∀ r : Fin n, RootPaths P R r)
    (events : List (Fin n × Point)) (hNodup : events.Nodup)
    (hEvents : ∀ e ∈ events, (trees e.1).BoundaryVisibilityEvent e.2) :
    events.length ≤ 2*(visibleEdges P R).card := by
  classical
  let eventKeys := events.toFinset
  let labels : List (Fin n × Fin n) := (visibleEdges P R).toList.flatMap fun e => [e,(e.2,e.1)]
  have info (e : ↥eventKeys) : ∃ child, e.val.1 ≠ child ∧ (trees e.val.1).paths child = [child] ∧
      parentRayWindow P R hCompact e.val.1 child = some ⟨e.val.1,e.val.2⟩ := by
    obtain ⟨hNew,hFront,hSee,hEvent⟩ := hEvents e.val (List.mem_toFinset.mp e.property)
    exact (trees e.val.1).visibility_change_is_child_window S hLeft hCompact hExterior hGP
      hNew hFront hSee hEvent
  let chosen (e : ↥eventKeys) := Classical.choose (info e)
  have chosen_spec (e : ↥eventKeys) := Classical.choose_spec (info e)
  have hLabel (e : ↥eventKeys) : (e.val.1,chosen e) ∈ labels := by
    have hChosenPath := (chosen_spec e).2.1
    have hWalk := (trees e.val.1).feasible (chosen e)
    have hSee := visible_of_single_arc (hChosenPath ▸ hWalk)
    rcases lt_or_gt_of_ne (fun he => (chosen_spec e).1 (hX he)) with hlt | hgt
    · have hVisible : (e.val.1,chosen e) ∈ visibleEdges P R := by
        simpa only [visibleEdges,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro hlt hSee
      exact List.mem_flatMap.mpr ⟨_,Finset.mem_toList.mpr hVisible,by simp⟩
    · have hRev : Sees R (P.pt (chosen e)) (P.pt e.val.1) := by rwa [Sees,segment_symm]
      have hVisible : (chosen e,e.val.1) ∈ visibleEdges P R := by
        simpa only [visibleEdges,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro hgt hRev
      exact List.mem_flatMap.mpr ⟨_,Finset.mem_toList.mpr hVisible,by simp⟩
  let encode (e : ↥eventKeys) : ↥labels.toFinset := ⟨(e.val.1,chosen e),List.mem_toFinset.mpr (hLabel e)⟩
  have hInj : Function.Injective encode := by
    intro a b h
    have hPair : (a.val.1,chosen a) = (b.val.1,chosen b) := congrArg
      (fun row : ↥labels.toFinset => row.val) h
    have hWin := congrArg (fun key : Fin n × Fin n => parentRayWindow P R hCompact key.1 key.2) hPair
    have hEq := (chosen_spec a).2.2.symm.trans (hWin.trans (chosen_spec b).2.2)
    exact Subtype.ext (Prod.ext (congrArg (fun key : Fin n × Fin n => key.1) hPair)
      (congrArg ParentRayWindow.endpoint (Option.some.inj hEq)))
  have hSize := Fintype.card_le_of_injective encode hInj
  rw [Fintype.card_coe,Fintype.card_coe] at hSize
  change events.toFinset.card ≤ labels.toFinset.card at hSize
  rw [List.toFinset_card_of_nodup hNodup] at hSize
  have hLen : labels.length = 2*(visibleEdges P R).card := by
    simp [labels,List.length_flatMap,List.map_const',Nat.mul_comm]
  exact hSize.trans (List.toFinset_card_le _ |>.trans_eq hLen)

/-- Adjacent source positions can differ only because the target is
directly visible at an endpoint or a visible child window hits the side. -/
theorem rootParents_boundary_change_covered (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (trees : ∀ r : Fin n, RootPaths P R r) {e : Fin n × Fin n} (he : e ∈ S.sides) (target : Fin n)
    (hChange : rootParents trees e.1 target ≠ rootParents trees e.2 target) :
    Sees R (P.pt target) (P.pt e.1) ∨ Sees R (P.pt target) (P.pt e.2) ∨
      ∃ child, target ≠ child ∧ (trees target).paths child = [child] ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          parentRayWindow P R hCompact target child = some ⟨target,boundarySidePoint P e r⟩ := by
  by_cases hs : Sees R (P.pt target) (P.pt e.1)
  · exact Or.inl hs
  by_cases ht : Sees R (P.pt target) (P.pt e.2)
  · exact Or.inr (Or.inl ht)
  exact Or.inr (Or.inr ((trees target).boundary_first_hop_change_witness
    S hLeft hCompact hExterior hGP he hs ht hChange))

end

end ConvexLean.PolygonVisibility.ParentJournal
