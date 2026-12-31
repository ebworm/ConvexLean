import ConvexLean.PolygonFunnelTrace
import ConvexLean.PolygonFunnelCorridor

/-! The support of an indexed geodesic lies on the correct side of each portal. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- Concatenation with the two time intervals identified explicitly. -/
private theorem append_visits {a b c : Point} {T U : ℝ} {f g : ℝ → Point}
    (h : Travel R a b T f) (k : Travel R b c U g) :
    ∃ w, Travel R a c (T+U) w ∧ (∀ t ≤ T, w t = f t) ∧ (∀ t, 0 ≤ t → w (T+t) = g t) := by
  let w := fun t => if t ≤ T then f t else g (t-T)
  have hFirst : ∀ t ≤ T, w t = f t := fun t ht => by simp [w,ht]
  have hSecond : ∀ t, 0 ≤ t → w (T+t) = g t := by
    intro t ht
    rcases eq_or_lt_of_le ht with he | hPos
    · subst t
      rw [add_zero,hFirst _ le_rfl,h.arrivesAt,k.starts]
    · have hLt : T < T+t := by linarith
      simp [w,hLt.not_ge]
  refine ⟨w,⟨add_nonneg h.time_nonneg k.time_nonneg,?_,?_,?_,?_⟩,hFirst,hSecond⟩
  · rw [hFirst 0 h.time_nonneg,h.starts]
  · intro t ht
    have hLt : T < t := by linarith [k.time_nonneg]
    simpa only [w,ite_eq_right hLt.not_ge] using k.arrives (t-T) (by linarith)
  · intro t
    by_cases ht : t ≤ T
    · rw [hFirst t ht]
      exact h.stays t
    · simpa only [w,ite_eq_right ht] using k.stays (t-T)
  · intro s t hst
    by_cases ht : t ≤ T
    · rw [hFirst t ht,hFirst s (hst.trans ht)]
      exact h.speed s t hst
    by_cases hs : s ≤ T
    · simp only [w,ite_eq_left hs,ite_eq_right ht]
      have hFrom := h.speed s T hs
      have hTo := k.speed 0 (t-T) (sub_nonneg.mpr (le_of_not_ge ht))
      rw [h.arrivesAt] at hFrom
      rw [k.starts] at hTo
      exact (euclideanTriangle (f s) b (g (t-T))).1.trans (by linarith)
    · simp only [w,ite_eq_right hs,ite_eq_right ht]
      have hBound := k.speed (s-T) (t-T) (sub_le_sub_right hst T)
      linarith

private theorem visible_leg_visits {a b : Point} (hSee : Sees R a b) :
    ∃ f, Travel R a b (euclideanDistance a b) f ∧
      ∀ x ∈ segment ℝ a b, ∃ t ∈ Set.Icc 0 (euclideanDistance a b), f t = x := by
  obtain ⟨f,h⟩ := travel_of_segment hSee
  let L := euclideanDistance a b
  refine ⟨f,h,?_⟩
  intro x hx
  have hLower : 0 ≤ L := h.time_nonneg
  by_cases hZero : L = 0
  · have hEqual : a = b := h.starts.symm.trans (hZero ▸ h.arrivesAt)
    have hX : x = a := by simpa [← hEqual,segment_same] using hx
    exact ⟨0,⟨le_rfl,hLower⟩,h.starts.trans hX.symm⟩
  have hPos : 0 < L := lt_of_le_of_ne hLower (Ne.symm hZero)
  have hOptimal : ∀ U g, Travel R a b U g → L ≤ U := by
    intro U g hg
    simpa [L,hg.starts,hg.arrivesAt] using hg.speed 0 U hg.time_nonneg
  obtain ⟨r,s,hr,hs,hSum,rfl⟩ := hx
  have hS : s ≤ 1 := by linarith
  have hTime : s*L ∈ Set.Icc 0 L := ⟨mul_nonneg hs hLower,(mul_le_mul_of_nonneg_right hS hLower).trans_eq (one_mul _)⟩
  have hAtEnd : f L = b := h.arrivesAt
  have hSee' : Sees R (f 0) (f L) := by rw [h.starts,hAtEnd]; exact hSee
  have hAffine := h.affine_on_visible_interval hOptimal le_rfl hPos le_rfl hTime hSee'
  refine ⟨s*L,hTime,?_⟩
  rw [h.starts,hAtEnd,sub_zero,sub_zero,mul_div_cancel_right₀ _ hZero] at hAffine
  simpa only [show 1-s=r by linarith] using hAffine

/-- The union of the actual straight edges of an indexed walk. -/
def vertexWalkSupport (P : Input n) : Fin n → List (Fin n) → Set Point
  | root, [] => {P.pt root}
  | root, next :: rest => segment ℝ (P.pt root) (P.pt next) ∪ vertexWalkSupport P next rest

theorem vertexTravel_visits_support {s t : Fin n} {path : List (Fin n)}
    (walk : VertexWalk P R s t path) (hStart : P.pt s ∈ R) :
    ∃ f, Travel R (P.pt s) (P.pt t) (walkDistance P s path) f ∧
      ∀ x ∈ vertexWalkSupport P s path, ∃ u ∈ Set.Icc 0 (walkDistance P s path), f u = x := by
  induction walk with
  | nil a =>
    obtain ⟨f,hf⟩ := travel_of_pointWalk (show PointWalk R (P.pt a) (P.pt a) [] from .nil _) hStart
    refine ⟨f,hf,?_⟩
    intro x hx
    have hEq : x = P.pt a := hx
    exact ⟨0,⟨le_rfl,le_rfl⟩,hf.starts.trans hEq.symm⟩
  | @cons a b c tail hEdge hTail ih =>
    obtain ⟨f,hf,hFVisits⟩ := visible_leg_visits hEdge
    obtain ⟨g,hg,hGVisits⟩ := ih (hEdge (right_mem_segment ℝ _ _))
    obtain ⟨w,hw,hFirst,hSecond⟩ := append_visits hf hg
    refine ⟨w,hw,?_⟩
    intro x hx
    rcases hx with hLeg | hLater
    · obtain ⟨time,hTime,hAt⟩ := hFVisits x hLeg
      exact ⟨time,⟨hTime.1,by
        change time ≤ euclideanDistance (P.pt a) (P.pt b) + walkDistance P b tail
        linarith [hTime.2,hg.time_nonneg]⟩,(hFirst time hTime.2).trans hAt⟩
    · obtain ⟨time,hTime,hAt⟩ := hGVisits x hLater
      exact ⟨euclideanDistance (P.pt a) (P.pt b)+time,
        ⟨add_nonneg hf.time_nonneg hTime.1,by
          change euclideanDistance (P.pt a) (P.pt b)+time ≤
            euclideanDistance (P.pt a) (P.pt b)+walkDistance P b tail
          linarith [hTime.2]⟩,(hSecond time hTime.1).trans hAt⟩

/-- The chosen shortest vertex path has a minimum-time traversal through every
point on its straight edges. -/
theorem RootPaths.minimum_route_visits_support {root : Fin n} (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (target : Fin n) (ha : P.pt root ∈ R) :
    let T := walkDistance P root (F.paths target)
    ∃ f, Travel R (P.pt root) (P.pt target) T f ∧
      (∀ U w, Travel R (P.pt root) (P.pt target) U w → T ≤ U) ∧
      ∀ x ∈ vertexWalkSupport P root (F.paths target), ∃ u ∈ Set.Icc 0 T, f u = x := by
  obtain ⟨f,hf,hVisits⟩ := vertexTravel_visits_support (F.feasible target) ha
  have hMinimum : ∀ U w, Travel R (P.pt root) (P.pt target) U w → walkDistance P root (F.paths target) ≤ U := by
    intro U w hw
    obtain ⟨M,g,hG,hOptimal⟩ := travel_exists_minimum hCompact hw
    obtain ⟨path,hPath,hLength⟩ := vertexWalk_of_minimum_travel S hLeft hG hOptimal
    have hShort := F.shortest target path hPath
    rw [hLength] at hShort
    exact hShort.trans (hOptimal _ _ hw)
  exact ⟨f,hf,hMinimum,hVisits⟩

/-- All chords of the chosen shortest vertex path are confined to the common
side of its endpoints at each portal. -/
theorem RootPaths.support_stays_near {root : Fin n} (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {p q : Point} (split : PortalSplit R p q) {target : Fin n}
    (ha : P.pt root ∈ split.near) (hb : P.pt target ∈ split.near) :
    vertexWalkSupport P root (F.paths target) ⊆ split.near := by
  obtain ⟨f,hf,hMinimum,hVisits⟩ := F.minimum_route_visits_support S hLeft hCompact target (split.near_subset ha)
  intro x hx
  obtain ⟨time,hTime,hAt⟩ := hVisits x hx
  have hStart : f 0 ∈ split.near := hf.starts.symm ▸ ha
  have hEnd : f (walkDistance P root (F.paths target)) ∈ split.near := hf.arrivesAt.symm ▸ hb
  have hStays := split.optimal_subpath_stays_near hf hMinimum le_rfl le_rfl hStart hEnd time hTime
  exact hAt ▸ hStays

/-- Restrict a vertex walk to any region containing its actual chords. -/
theorem vertexWalk_of_support_subset {s t : Fin n} {path : List (Fin n)}
    (walk : VertexWalk P R s t path) {region : Set Point} (hSubset : vertexWalkSupport P s path ⊆ region) :
    VertexWalk P region s t path := by
  induction walk with
  | nil => exact .nil _
  | cons _ _ ih => exact .cons (Set.subset_union_left.trans hSubset) (ih (Set.subset_union_right.trans hSubset))

private theorem walk_destination_unique {s a b : Fin n} {path : List (Fin n)} {region region' : Set Point}
    (hA : VertexWalk P region s a path) (hB : VertexWalk P region' s b path) : a = b := by
  induction hA with
  | nil => cases hB; rfl
  | cons _ _ ih => cases hB with | cons _ hTail => exact ih hTail

/-- Both closed fork arms, including the closing portal, belong to the near side. -/
theorem FunnelBoundary.trace_stays_near {root : Fin n} {F : RootPaths P R root}
    {p q : Fin n} (B : FunnelBoundary F p q) (S : PolygonSides P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near) :
    B.trace.support P ⊆ split.near := by
  have hPortal : Sees split.near (P.pt p) (P.pt q) := by
    rw [Sees,← split.shared]
    exact Set.inter_subset_left
  have hRestricted (s : Fin n) (hs : P.pt s ∈ split.near) : VertexWalk P split.near root s (F.paths s) :=
    vertexWalk_of_support_subset (F.feasible s) (F.support_stays_near S hLeft hCompact split hRoot hs)
  have hArm {s : Fin n} {arm : List (Fin n)} (hs : P.pt s ∈ split.near)
      (hSplit : F.paths s = F.paths B.cusp ++ arm) : VertexWalk P split.near B.cusp s arm := by
    have hAll := hRestricted s hs
    rw [hSplit] at hAll
    obtain ⟨mid,hPre,hPost⟩ := Walk.append_iff.mp hAll
    have hEq := walk_destination_unique hPre (F.feasible B.cusp)
    exact hEq ▸ hPost
  have hCycle := B.cycle_walk_of_arms
    (hArm (hPortal (left_mem_segment ℝ _ _)) B.left_path)
    (hArm (hPortal (right_mem_segment ℝ _ _)) B.right_path) hPortal
  intro w hw
  obtain ⟨edge,hEdge,hPoint⟩ := hw
  have hArc := Trace.ofCycle_arcs B.cycleVertices_nodup ((by decide : 2 ≤ 3).trans B.cycleVertices_length)
    (show B.cycleVertices.head? = some B.cusp from rfl)
    (show Walk (fun u v => Sees split.near (P.pt u) (P.pt v)) B.cusp B.cusp (B.cycleVertices.tail ++ [B.cusp])
      from by simpa only [VertexWalk,FunnelBoundary.cycleVertices,List.cons_append,List.tail_cons,List.append_assoc] using hCycle)
    hEdge
  exact hArc hPoint

end

end ConvexLean.PolygonVisibility.ParentJournal
