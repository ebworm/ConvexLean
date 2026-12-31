import ConvexLean.PolygonFunnelBoundaryTransitions

/-! Aggregate the exact endpoint and nonvertex event counts along a
walk with distinct boundary vertices. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open scoped Classical

variable {n : ℕ} {P : Input n} {R : Set Point}

def polygonSideEventIndex (trees : ∀ v : Fin n, RootPaths P R v) (S : PolygonSides P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1) (e : Fin n × Fin n) :
    Finset (ℝ × Fin n) :=
  if he : e ∈ S.sides then sideEventIndex trees e (sideVisibilityEvents_finite S hLeft hCompact hOutside hGP hX trees he) 0
  else ∅

theorem polygonSideEventIndex_mem {trees : ∀ v : Fin n, RootPaths P R v} {S : PolygonSides P R}
    {hLeft : S.LeftNeighborhood} {hCompact : IsCompact R} {hOutside : IsPreconnected Rᶜ}
    {hGP : Projection.GeneralPosition P} {hX : Function.Injective fun u => (P.pt u).1} {e : Fin n × Fin n}
    (he : e ∈ S.sides) {time : ℝ} {target : Fin n} :
    (time,target) ∈ polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX e ↔
    time ∈ Set.Ioo (0 : ℝ) 1 ∧ (trees target).BoundaryVisibilityEvent (boundarySidePoint P e time) := by
  rw [polygonSideEventIndex,dif_pos he,mem_sideEventIndex]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,h.1.1⟩⟩

theorem endpointVisibleCount_budget (hX : Function.Injective fun u => (P.pt u).1)
    (roots : List (Fin n)) (hRoots : roots.Nodup) :
    (roots.map (endpointVisibleCount P R)).sum ≤ n+2*(visibleEdges P R).card := by
  let targets (r : Fin n) := (Finset.univ.filter fun v => Sees R (P.pt v) (P.pt r)).toList
  have hNodup (r : Fin n) (_ : r ∈ roots) : (targets r).Nodup := Finset.nodup_toList _
  have hSee (r : Fin n) (_ : r ∈ roots) (v : Fin n) (hv : v ∈ targets r) : Sees R (P.pt v) (P.pt r) :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
  have hBudget := endpointVisibilityScanBudget hX roots hRoots targets hNodup hSee
  change (roots.map fun r => endpointVisibleCount P R r).sum ≤ _
  simpa [targets,endpointVisibleCount,List.length_flatMap] using hBudget

theorem polygonSideEventIndex_budget (trees : ∀ v : Fin n, RootPaths P R v) (S : PolygonSides P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (sides : List (Fin n × Fin n)) (hDistinct : sides.Nodup) (hSides : ∀ e ∈ sides, e ∈ S.sides) :
    (sides.map fun e => (polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX e).card).sum ≤
      2*(visibleEdges P R).card := by
  let index := polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX
  let point (e : Fin n × Fin n) (t : ℝ × Fin n) := (t.2,boundarySidePoint P e t.1)
  let events := sides.flatMap fun e => (index e).toList.map (point e)
  have hOn (e : Fin n × Fin n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      boundarySidePoint P e t ∈ segment ℝ (P.pt e.1) (P.pt e.2) :=
    ⟨1-t,t,sub_nonneg.mpr ht.2.le,ht.1.le,by ring,rfl⟩
  have hInject (e : Fin n × Fin n) (he : e ∈ sides) : Function.Injective (point e) := by
    intro a b hEq
    have hSecond : a.2 = b.2 := congrArg Prod.fst hEq
    have hDx : (P.pt e.2).1-(P.pt e.1).1 ≠ 0 := sub_ne_zero.mpr (fun heq =>
      (S.distinctEndpoints e (hSides e he)) (hX heq).symm)
    have hCoord := congrArg (fun q : Fin n × Point => q.2.1) hEq
    change (1-a.1)*(P.pt e.1).1+a.1*(P.pt e.2).1 = (1-b.1)*(P.pt e.1).1+b.1*(P.pt e.2).1 at hCoord
    have hZero : (a.1-b.1)*((P.pt e.2).1-(P.pt e.1).1) = 0 := by linear_combination hCoord
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_right hDx)) hSecond
  have hNodup : events.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun e he => (Finset.nodup_toList _).map (hInject e he),?_⟩
    apply List.Pairwise.imp_of_mem _ hDistinct
    intro e f he hf hNe x hx hy
    obtain ⟨⟨t,u⟩,ht,heq⟩ := List.mem_map.mp hx
    obtain ⟨⟨s,v⟩,hs,hfq⟩ := List.mem_map.mp hy
    obtain ⟨hTime,hEvent⟩ := (polygonSideEventIndex_mem (hSides e he)).mp (Finset.mem_toList.mp ht)
    obtain ⟨hOtherTime,_⟩ := (polygonSideEventIndex_mem (hSides f hf)).mp (Finset.mem_toList.mp hs)
    have hSame : boundarySidePoint P e t = boundarySidePoint P f s := congrArg Prod.snd (heq.trans hfq.symm)
    exact hNe (S.uniqueSide e (hSides e he) f (hSides f hf) _
      (fun w hw => hEvent.1 ⟨w,hw.symm⟩) (hOn e hTime) (hSame.symm ▸ hOn f hOtherTime))
  have hReal (x : Fin n × Point) (hx : x ∈ events) : (trees x.1).BoundaryVisibilityEvent x.2 := by
    obtain ⟨e,he,hIn⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨t,v⟩,ht,rfl⟩ := List.mem_map.mp hIn
    exact ((polygonSideEventIndex_mem (hSides e he)).mp (Finset.mem_toList.mp ht)).2
  have hBound := boundaryVisibilityEvents_budget S hLeft hCompact hOutside hGP hX trees events hNodup hReal
  simpa [events,index,List.length_flatMap] using hBound

end

end ConvexLean.PolygonVisibility.ParentJournal
