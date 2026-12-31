import ConvexLean.PolygonLocallyTautWalk
import ConvexLean.PolygonFunnelFramePlan

/-! Read the last corner of a shortest-path prefix from its stored parent. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open scoped List
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

theorem chosenVertexParent_eq_none_iff {F : RootPaths P R root} {v : Fin n} :
    chosenVertexParent F v = none ↔ v = root := by
  constructor
  · intro h
    by_contra hNe
    obtain ⟨p,_,hAppend⟩ := chosenVertexParent_exists (F := F) (fun he => hNe he.symm)
    rw [chosenVertexParent_of_append hAppend] at h
    cases h
  · rintro rfl
    simp [chosenVertexParent,F.root_path_nil]

theorem chosenVertexParent_eq_some_iff_path {F : RootPaths P R root} {v a : Fin n} :
    chosenVertexParent F v = some a ↔ F.paths v = F.paths a ++ [v] := by
  refine ⟨?_,chosenVertexParent_of_append⟩
  intro h
  have hNe : root ≠ v := by
    intro he
    have hNone := (chosenVertexParent_eq_none_iff (F := F)).mpr he.symm
    rw [h] at hNone
    cases hNone
  obtain ⟨p,_,hAppend⟩ := chosenVertexParent_exists hNe
  have hp : p = a := Option.some.inj ((chosenVertexParent_of_append hAppend).symm.trans h)
  exact hp ▸ hAppend

theorem noVertexShortcut_append_of_chosen_corner (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) {v t : Fin n}
    (hCorner : ∀ a, chosenVertexParent F v = some a →
      orient (P.pt a) (P.pt v) (P.pt t) ≠ 0 →
      ∀ u ∈ openSegment ℝ (P.pt a) (P.pt v),
      ∀ w ∈ openSegment ℝ (P.pt v) (P.pt t), ¬ Sees R u w) :
    NoVertexShortcut P R (root :: F.paths v ++ [t]) := by
  cases hParent : chosenVertexParent F v with
  | none =>
    have hv : v = root := chosenVertexParent_eq_none_iff.mp hParent
    subst v
    intro a b c u w hTriple
    have hLength := hTriple.length_le
    simp [F.root_path_nil] at hLength
  | some a =>
    have hAppend := chosenVertexParent_eq_some_iff_path.mp hParent
    have hTaut : NoVertexShortcut P R (root :: F.paths v) :=
      minimumVertexWalk_no_shortcut S hLeft hCompact (F.feasible v) (F.shortest v)
    apply hTaut.snoc
    intro x y hSuffix
    obtain ⟨pre,hPath⟩ := hSuffix
    have hLeftEnd : (root :: F.paths v).getLast? = some v := by
      rw [hAppend]
      change ((root :: F.paths a) ++ [v]).getLast? = some v
      rw [List.getLast?_append]
      rfl
    have hRightEnd : (pre ++ [x,y]).getLast? = some y := by
      rw [List.getLast?_append]
      rfl
    have hy : y = v :=
      Option.some.inj (hRightEnd.symm.trans ((congrArg List.getLast? hPath).symm.trans hLeftEnd))
    subst y
    have hRead : chosenVertexParent F v = some x := by
      unfold chosenVertexParent
      rw [hPath,show pre ++ [x,v] = (pre ++ [x]) ++ [v] by simp [List.append_assoc],
        List.dropLast_concat,List.getLast?_append]
      rfl
    exact hCorner x hRead

theorem append_path_of_chosen_corner (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P) {v t : Fin n}
    (hFresh : t ∉ root :: F.paths v) (hSee : Sees R (P.pt v) (P.pt t))
    (hCorner : ∀ a, chosenVertexParent F v = some a →
      orient (P.pt a) (P.pt v) (P.pt t) ≠ 0 →
      ∀ u ∈ openSegment ℝ (P.pt a) (P.pt v),
      ∀ w ∈ openSegment ℝ (P.pt v) (P.pt t), ¬ Sees R u w) :
    F.paths t = F.paths v ++ [t] :=
  F.append_path_of_no_shortcut S hLeft hCompact hOutside hGP hFresh hSee
    (noVertexShortcut_append_of_chosen_corner F S hLeft hCompact hCorner)

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
