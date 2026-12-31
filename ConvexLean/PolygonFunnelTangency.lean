import ConvexLean.VisibilityDeltaGeodesic

/-! Earlier vertices on a shortest funnel arm cannot bypass its predecessor. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem last_vertex_of_walk {s t : Fin n} {path : List (Fin n)} (h : VertexWalk P R s t path) :
    (s :: path).getLast? = some t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

/-- A chosen geodesic with at least two remaining edges cannot see its target
from the current vertex. -/
theorem RootPaths.cannot_skip_later_vertex (F : RootPaths P R root) (hGP : Projection.GeneralPosition P)
    {w v t : Fin n} {pre rest : List (Fin n)}
    (hSplit : F.paths t = pre ++ w :: v :: rest) (hRest : rest ≠ []) :
    ¬ Sees R (P.pt w) (P.pt t) := by
  have hWalk := F.feasible t
  rw [hSplit] at hWalk
  obtain ⟨mid,hBefore,hAfter⟩ := Walk.append_iff.mp hWalk
  cases hAfter with
  | cons hInto hTail =>
    have hFront : VertexWalk P R root w (pre ++ [w]) := hBefore.append (.cons hInto (.nil w))
    have hFull : F.paths t = (pre ++ [w]) ++ v :: rest := by simpa [List.append_assoc] using hSplit
    have hMinimum := F.shortest t
    rw [hFull] at hMinimum
    have hTailMin := minimum_walk_suffix hFront hMinimum
    have hSimple := F.nodup t
    rw [hSplit,← List.cons_append] at hSimple
    have hTailSimple := hSimple.of_append_right
    have hLast := last_vertex_of_walk hTail
    rw [List.getLast?_cons_cons] at hLast
    have hNe : w ≠ t := fun he => (List.nodup_cons.mp hTailSimple).1 (he.symm ▸ List.mem_of_getLast? hLast)
    intro hVisible
    have hOne := (visible_iff_shortest_hop hNe hGP hTail hTailSimple hTailMin).mp hVisible
    exact hRest (List.cons.inj hOne).2

/-- Every earlier vertex on the same arm is invisible to its new target. -/
theorem RootPaths.predecessor_first_visible_on_arm (F : RootPaths P R root) (hGP : Projection.GeneralPosition P)
    {t v : Fin n} (hOrdinary : F.paths t = F.paths v ++ [t])
    {pre suffix : List (Fin n)} (hArm : F.paths v = pre ++ suffix ++ [v]) :
    ∀ w ∈ pre, ¬ Sees R (P.pt w) (P.pt t) := by
  intro w hw
  obtain ⟨before,after,hAt⟩ := List.mem_iff_append.mp hw
  have hSplit : F.paths t = before ++ w :: (after ++ suffix ++ [v,t]) := by
    simpa [hAt,hArm,List.append_assoc] using hOrdinary
  by_cases hEmpty : after ++ suffix = []
  · have he : F.paths t = before ++ w :: v :: [t] := by simpa [List.append_assoc,hEmpty] using hSplit
    exact F.cannot_skip_later_vertex hGP he (by simp)
  · obtain ⟨next,rest,hRest⟩ := List.exists_cons_of_ne_nil hEmpty
    have he : F.paths t = before ++ w :: next :: (rest ++ [v,t]) := by
      simpa [← List.append_assoc,hRest] using hSplit
    exact F.cannot_skip_later_vertex hGP he (by simp)

end ConvexLean.PolygonVisibility.ParentJournal
