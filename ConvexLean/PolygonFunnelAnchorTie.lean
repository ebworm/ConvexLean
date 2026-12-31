import ConvexLean.PolygonFunnelAnchorTiePaths
import ConvexLean.PolygonFunnelMapWindow

/-! Distinct shortest-path anchors of a nonvertex point are the endpoints
of one directed parent edge, and the query lies on its outward window. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem terminal_of_route {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path) :
    (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem twice_collinear {c x a b : Point} (hNe : c ≠ x)
    (ha : orient c x a = 0) (hb : orient c x b = 0) : orient c a b = 0 := by
  obtain ⟨s,hs⟩ := affine_parameter_of_collinear hNe ha
  obtain ⟨t,ht⟩ := affine_parameter_of_collinear hNe hb
  rw [hs,ht]
  unfold orient
  change (((1-s)*c.1+s*x.1)-c.1)*(((1-t)*c.2+t*x.2)-c.2)-
    (((1-s)*c.2+s*x.2)-c.2)*(((1-t)*c.1+t*x.1)-c.1) = 0
  ring

private theorem castSucc_injective_local : Function.Injective (Fin.castSucc : Fin n → Fin (n+1)) :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin (n+1) => i.val) h)

private theorem mapped_pair_of_suffix {old : List (Fin n)} {pre : List (Fin (n+1))} {a b : Fin n}
    (h : old.map Fin.castSucc = pre ++ [a.castSucc,b.castSucc]) : [a,b] <:+: old := by
  have hRev : old.reverse.map Fin.castSucc = b.castSucc :: a.castSucc :: pre.reverse := by
    simpa [List.reverse_append,List.map_reverse] using congrArg List.reverse h
  cases hOld : old.reverse with
  | nil => simp [hOld] at hRev
  | cons x rest =>
    cases hRest : rest with
    | nil => simp [hOld,hRest] at hRev
    | cons y tail =>
      have hSame : x.castSucc :: y.castSucc :: tail.map Fin.castSucc = b.castSucc :: a.castSucc :: pre.reverse := by
        simpa only [hOld,hRest,List.map_cons] using hRev
      obtain ⟨hB,hRestSame⟩ := List.cons.inj hSame
      have hA := (List.cons.inj hRestSame).1
      have hReverse : old.reverse = b :: a :: tail := by
        rw [hOld,hRest,castSucc_injective_local hB,castSucc_injective_local hA]
      have hOldEq : old = tail.reverse ++ [a,b] := by
        simpa [List.reverse_cons,List.append_assoc] using congrArg List.reverse hReverse
      exact ⟨tail.reverse,[],by simp [hOldEq]⟩

private theorem parent_of_collinear_arm (F : RootPaths P R root) (hGP : Projection.GeneralPosition P)
    {x : Point} (hNew : x ∉ Set.range P.pt) {a b : Fin n} (hDifferent : a ≠ b)
    {pre suffix : List (Fin (n+1))}
    (hSuffix : (root :: F.paths b).map Fin.castSucc = pre ++ a.castSucc :: suffix)
    (hNodup : (a.castSucc :: suffix).Nodup) (hTip : b.castSucc ∈ suffix)
    (hCollinear : ∀ u ∈ suffix, orient (P.pt a) x ((addQueryPoint P x hNew).pt u) = 0) :
    F.paths b = F.paths a ++ [b] := by
  have hX : P.pt a ≠ x := fun h => hNew ⟨a,h⟩
  have hB : orient (P.pt a) x (P.pt b) = 0 := by
    simpa using hCollinear b.castSucc hTip
  have hOnly (w : Fin (n+1)) (hw : w ∈ suffix) : w = b.castSucc := by
    have hMem : w ∈ (root :: F.paths b).map Fin.castSucc := by
      rw [hSuffix]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hMem
    have hu : u ≠ a := fun he => by
      subst u
      exact (List.nodup_cons.mp hNodup).1 hw
    have hU : orient (P.pt a) x (P.pt u) = 0 := by simpa using hCollinear u.castSucc hw
    have hOrientation := twice_collinear hX hB hU
    by_contra hNe
    exact hGP a b u hDifferent hu.symm (fun he => hNe (congrArg Fin.castSucc he.symm)) hOrientation
  have hOne : suffix = [b.castSucc] := by
    cases hs : suffix with
    | nil => simp [hs] at hTip
    | cons w trail =>
      have hw : w = b.castSucc := hOnly w (by simp [hs])
      have hNone : b.castSucc ∉ trail := by
        have hN : (a.castSucc :: (b.castSucc :: trail)).Nodup := by simpa only [hs,hw] using hNodup
        exact (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
      cases trail with
      | nil => simp [hw]
      | cons u rest =>
        have he : u = b.castSucc := hOnly u (by simp [hs])
        exact (hNone (he ▸ List.mem_cons_self)).elim
  rw [hOne] at hSuffix
  exact F.predecessor_of_infix (mapped_pair_of_suffix hSuffix)

private theorem old_anchor_in_fork_arm (F : RootPaths P R root) {v : Fin n}
    {pre : List (Fin (n+1))} {start : Fin (n+1)} {tail : List (Fin (n+1))}
    (h : (root :: F.paths v).map Fin.castSucc = pre ++ start :: tail) :
    v.castSucc ∈ start :: tail := by
  have hLast : ((root :: F.paths v).map Fin.castSucc).getLast? = some v.castSucc := by
    rw [List.getLast?_map,terminal_of_route (F.feasible v)]
    rfl
  rw [h,List.getLast?_append_of_ne_nil _ (by simp)] at hLast
  exact List.mem_of_getLast? hLast

/-- The only possible tied anchors are a vertex and its own parent. -/
theorem RootPaths.tied_anchors_form_parent_edge (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    {x : Point} (hNew : x ∉ Set.range P.pt) {a b : Fin n} (hNe : a ≠ b)
    (ha : F.IsAnchor a x) (hb : F.IsAnchor b x) :
    (F.paths b = F.paths a ++ [b] ∧ orient (P.pt a) (P.pt b) x = 0) ∨
      (F.paths a = F.paths b ++ [a] ∧ orient (P.pt b) (P.pt a) x = 0) := by
  obtain ⟨fork⟩ := F.anchor_tie_fork S hLeft hCompact hExterior hGP hNew hNe ha hb
  have hBaseMem : fork.fork.start ∈ (root :: F.paths a).map Fin.castSucc := by
    rw [fork.left_suffix]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨c,_,hStart⟩ := List.mem_map.mp hBaseMem
  have haMem := old_anchor_in_fork_arm F fork.left_suffix
  have hbMem := old_anchor_in_fork_arm F fork.right_suffix
  have hAC : orient (P.pt c) x (P.pt a) = 0 := by
    rcases List.mem_cons.mp haMem with he | hTail
    · have he' : a = c := castSucc_injective_local (he.trans hStart.symm)
      simp [he',orient]
    · simpa only [← hStart,addQueryPoint_old] using fork.collinear a.castSucc (Or.inl hTail)
  have hBC : orient (P.pt c) x (P.pt b) = 0 := by
    rcases List.mem_cons.mp hbMem with he | hTail
    · have he' : b = c := castSucc_injective_local (he.trans hStart.symm)
      simp [he',orient]
    · simpa only [← hStart,addQueryPoint_old] using fork.collinear b.castSucc (Or.inr hTail)
  by_cases hA : c = a
  · subst c
    have hSuffix : (root :: F.paths b).map Fin.castSucc = fork.rightPrefix ++ a.castSucc :: fork.fork.second := by
      rw [hStart]
      exact fork.right_suffix
    have hNo := fork.fork.second_nodup
    have hNodup : (a.castSucc :: fork.fork.second).Nodup := by
      rw [hStart]
      exact hNo.of_append_left
    have hTip := (List.mem_cons.mp hbMem).resolve_left
      (fun he => hNe (castSucc_injective_local (he.trans hStart.symm)).symm)
    refine Or.inl ⟨parent_of_collinear_arm F hGP hNew hNe hSuffix hNodup hTip ?_,?_⟩
    · intro u hu
      simpa only [← hStart,addQueryPoint_old] using fork.collinear u (Or.inr hu)
    · rw [orient_swap_last]
      simp [hBC]
  · have hB : c = b := by
      by_contra hB
      exact hGP c a b hA hB hNe (twice_collinear (fun h => hNew ⟨c,h⟩) hAC hBC)
    subst c
    have hSuffix : (root :: F.paths a).map Fin.castSucc = fork.leftPrefix ++ b.castSucc :: fork.fork.first := by
      rw [hStart]
      exact fork.left_suffix
    have hNo := fork.fork.first_nodup
    have hNodup : (b.castSucc :: fork.fork.first).Nodup := by
      rw [hStart]
      exact hNo.of_append_left
    have hTip := (List.mem_cons.mp haMem).resolve_left
      (fun he => hNe (castSucc_injective_local (he.trans hStart.symm)))
    refine Or.inr ⟨parent_of_collinear_arm F hGP hNew hNe.symm hSuffix hNodup hTip ?_,?_⟩
    · intro u hu
      simpa only [← hStart,addQueryPoint_old] using fork.collinear u (Or.inl hu)
    · rw [orient_swap_last]
      simp [hAC]

private theorem distance_affine_abs (a b : Point) (k : ℝ) :
    euclideanDistance a ((1-k) • a+k • b) = |k| * euclideanDistance a b := by
  unfold euclideanDistance
  change Real.sqrt (((1-k)*a.1+k*b.1-a.1)^2+((1-k)*a.2+k*b.2-a.2)^2) = _
  have he : ((1-k)*a.1+k*b.1-a.1)^2+((1-k)*a.2+k*b.2-a.2)^2 =
      k^2*((b.1-a.1)^2+(b.2-a.2)^2) := by ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

private theorem tied_parent_score_on_ray (F : RootPaths P R root) {a b : Fin n} {x : Point}
    (hNe : a ≠ b) (hNew : x ∉ Set.range P.pt)
    (hParent : F.paths b = F.paths a ++ [b]) (hCol : orient (P.pt a) (P.pt b) x = 0)
    (ha : F.IsAnchor a x) (hb : F.IsAnchor b x) :
    ∃ s > 0, x = outwardRay (P.pt a) (P.pt b) s ∧ s ∈ VisibleRayTimes R (P.pt a) (P.pt b) := by
  let A := P.pt a
  let B := P.pt b
  have hPoints : A ≠ B := P.distinct.ne hNe
  have hEqScore := le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
  unfold RootPaths.anchorScore at hEqScore
  rw [hParent,walkDistance_append (F.feasible a)] at hEqScore
  simp only [walkDistance,add_zero] at hEqScore
  have hEq : euclideanDistance A x = euclideanDistance A B+euclideanDistance B x := by
    linarith only [hEqScore]
  obtain ⟨k,hk⟩ := affine_parameter_of_collinear hPoints hCol
  have hFromA : euclideanDistance A x = |k| * euclideanDistance A B := by rw [hk,distance_affine_abs]
  have hFromB : euclideanDistance B x = |1-k| * euclideanDistance A B := by
    rw [hk,show (1-k) • A+k • B = (1-(1-k)) • B+(1-k) • A by rw [sub_sub_cancel]; abel,
      distance_affine_abs,euclideanDistance_comm B A]
  rw [hFromA,hFromB] at hEq
  have hDist := distance_pos_of_points_ne hPoints
  have hCoeffProduct : (|k| - (1 + |1-k|)) * euclideanDistance A B = 0 := by
    linear_combination hEq
  have hCoeff : |k| = 1 + |1-k| :=
    sub_eq_zero.mp ((mul_eq_zero.mp hCoeffProduct).resolve_right hDist.ne')
  have hOne : 1 ≤ k := by
    by_contra! hSmall
    rw [abs_of_nonneg (sub_nonneg.mpr hSmall.le)] at hCoeff
    by_cases hPos : 0 ≤ k
    · rw [abs_of_nonneg hPos] at hCoeff
      linarith only [hCoeff,hSmall]
    · rw [abs_of_neg (lt_of_not_ge hPos)] at hCoeff
      linarith only [hCoeff]
  have hStrict : 1 < k := lt_of_le_of_ne hOne fun h => hNew ⟨b,by
    have hEqB : x = B := by simpa [← h] using hk
    exact hEqB.symm⟩
  let s := k-1
  have hs : 0 < s := sub_pos.mpr hStrict
  have hRay : x = outwardRay A B s := by
    rw [hk]
    apply Prod.ext
    · change (1-k)*A.1+k*B.1 = B.1+(k-1)*(B.1-A.1)
      ring
    · change (1-k)*A.2+k*B.2 = B.2+(k-1)*(B.2-A.2)
      ring
  exact ⟨s,hs,hRay,hs.le,hRay ▸ hb.1⟩

/-- Exactly the geometry required by a full-map tie event: the two
anchors are a genuine parent edge and the nonvertex query lies beyond
the child in its visible outward window. -/
theorem RootPaths.tied_anchors_lie_on_parent_ray (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    {x : Point} (hNew : x ∉ Set.range P.pt) {a b : Fin n} (hNe : a ≠ b)
    (ha : F.IsAnchor a x) (hb : F.IsAnchor b x) :
    (F.paths b = F.paths a ++ [b] ∧ ∃ s > 0,
      x = outwardRay (P.pt a) (P.pt b) s ∧ s ∈ VisibleRayTimes R (P.pt a) (P.pt b)) ∨
    (F.paths a = F.paths b ++ [a] ∧ ∃ s > 0,
      x = outwardRay (P.pt b) (P.pt a) s ∧ s ∈ VisibleRayTimes R (P.pt b) (P.pt a)) := by
  rcases F.tied_anchors_form_parent_edge S hLeft hCompact hExterior hGP hNew hNe ha hb with h | h
  · exact Or.inl ⟨h.1,tied_parent_score_on_ray F hNe hNew h.1 h.2 ha hb⟩
  · exact Or.inr ⟨h.1,tied_parent_score_on_ray F hNe.symm hNew h.1 h.2 hb ha⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
