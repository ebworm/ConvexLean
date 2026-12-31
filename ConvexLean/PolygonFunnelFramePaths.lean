import ConvexLean.PolygonFunnelArmFrame
import ConvexLean.PolygonFunnelTreePortal

/-! A frame stores two suffixes of the chosen root paths. Their first
shared vertex is the cusp and their remaining vertices are disjoint. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (Balanced size)
open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

structure FunnelFrame.Paths (frame : FunnelFrame n) (F : RootPaths P R root) where
  leftTail : List (Fin n)
  rightTail : List (Fin n)
  left_balanced : Balanced P frame.leftArm
  right_balanced : Balanced P frame.rightArm
  left_lines : frame.leftArm.lines = frame.cusp :: leftTail
  right_lines : frame.rightArm.lines = frame.cusp :: rightTail
  left_path : F.paths frame.leftTip = F.paths frame.cusp ++ leftTail
  right_path : F.paths frame.rightTip = F.paths frame.cusp ++ rightTail
  separate : ∀ x ∈ leftTail, x ∉ rightTail

private theorem end_of_walk {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path) :
    (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem arm_in_path {F : RootPaths P R root} {c tip : Fin n} {path : List (Fin n)}
    (hPath : F.paths tip = F.paths c ++ path) : c :: path <:+: root :: F.paths tip := by
  obtain ⟨pre,hPre⟩ := List.getLast?_eq_some_iff.mp (end_of_walk (F.feasible c))
  rw [hPath,← List.cons_append,hPre,List.append_assoc]
  exact List.infix_append_right

theorem FunnelFrame.Paths.left_tip {frame : FunnelFrame n} {F : RootPaths P R root} (h : frame.Paths F) :
    frame.leftArm.lines.getLast? = some frame.leftTip := by
  rw [h.left_lines]
  exact end_of_walk (F.suffix_from_cusp h.left_path)

theorem FunnelFrame.Paths.right_tip {frame : FunnelFrame n} {F : RootPaths P R root} (h : frame.Paths F) :
    frame.rightArm.lines.getLast? = some frame.rightTip := by
  rw [h.right_lines]
  exact end_of_walk (F.suffix_from_cusp h.right_path)

theorem FunnelFrame.Paths.left_nodup {frame : FunnelFrame n} {F : RootPaths P R root} (h : frame.Paths F) :
    frame.leftArm.lines.Nodup := by
  rw [h.left_lines]
  exact (F.nodup _).sublist (arm_in_path h.left_path).sublist

theorem FunnelFrame.Paths.right_nodup {frame : FunnelFrame n} {F : RootPaths P R root} (h : frame.Paths F) :
    frame.rightArm.lines.Nodup := by
  rw [h.right_lines]
  exact (F.nodup _).sublist (arm_in_path h.right_path).sublist

/-- Two nonempty tails give the genuine fork used by the tangent proofs. -/
def FunnelFrame.Paths.boundary {frame : FunnelFrame n} {F : RootPaths P R root} (h : frame.Paths F)
    {u v : Fin n} {left right : List (Fin n)} (hl : h.leftTail = u :: left) (hr : h.rightTail = v :: right)
    (hPortal : Sees R (P.pt frame.leftTip) (P.pt frame.rightTip)) :
    FunnelBoundary F frame.leftTip frame.rightTip where
  cusp := frame.cusp
  u := u
  v := v
  left := left
  right := right
  different := by
    intro he
    apply h.separate u (by rw [hl]; exact List.mem_cons_self)
    rw [hr,← he]
    exact List.mem_cons_self
  left_path := by rw [← hl]; exact h.left_path
  right_path := by rw [← hr]; exact h.right_path
  portal := hPortal

private theorem visible_suffix_is_direct {F : RootPaths P R root} (hGP : Projection.GeneralPosition P)
    {a b : Fin n} {tail : List (Fin n)} (hNe : a ≠ b) (hPath : F.paths b = F.paths a ++ tail)
    (hVisible : Sees R (P.pt a) (P.pt b)) : F.paths b = F.paths a ++ [b] := by
  have hWalk := F.suffix_from_cusp hPath
  have hSimple := (F.nodup b).sublist (arm_in_path hPath).sublist
  have hShortest := F.shortest b
  rw [hPath] at hShortest
  have hMinimum := minimum_walk_suffix (F.feasible a) hShortest
  have hTail := (visible_iff_shortest_hop hNe hGP hWalk hSimple hMinimum).mp hVisible
  rw [hPath,hTail]

/-- If a tail is empty, the visible portal is the direct final tree edge
to the other endpoint. -/
theorem FunnelFrame.Paths.portal_tree_edge {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) (hGP : Projection.GeneralPosition P) (hNe : frame.leftTip ≠ frame.rightTip)
    (hVisible : Sees R (P.pt frame.leftTip) (P.pt frame.rightTip))
    (hEmpty : h.leftTail = [] ∨ h.rightTail = []) : F.TreeEdge frame.leftTip frame.rightTip := by
  rcases hEmpty with hl | hr
  · have hCus : frame.cusp = frame.leftTip := Option.some.inj (by
      simpa only [h.left_lines,hl,List.getLast?_singleton] using h.left_tip)
    have hPath : F.paths frame.rightTip = F.paths frame.leftTip ++ h.rightTail := by
      rw [← hCus]
      exact h.right_path
    exact F.tree_edge_from_last_parent (visible_suffix_is_direct hGP hNe hPath hVisible)
  · have hCus : frame.cusp = frame.rightTip := Option.some.inj (by
      simpa only [h.right_lines,hr,List.getLast?_singleton] using h.right_tip)
    have hPath : F.paths frame.leftTip = F.paths frame.rightTip ++ h.leftTail := by
      rw [← hCus]
      exact h.left_path
    have hReverse : Sees R (P.pt frame.rightTip) (P.pt frame.leftTip) := by
      rw [Sees,segment_symm]
      exact hVisible
    exact F.treeEdge_symm (F.tree_edge_from_last_parent (visible_suffix_is_direct hGP hNe.symm hPath hReverse))

private theorem direct_child_cannot_minimize {F : RootPaths P R root} {a b t : Fin n}
    (hChild : F.paths b = F.paths a ++ [b]) (hParent : F.paths t = F.paths b ++ [t])
    (hVisible : Sees R (P.pt a) (P.pt t)) (hTurn : orient (P.pt a) (P.pt t) (P.pt b) ≠ 0) : False := by
  have hShort := F.shortest t _ ((F.feasible a).append (.cons hVisible (.nil _)))
  rw [hParent,walkDistance_append (F.feasible b),walkDistance_append (F.feasible a),hChild,
    walkDistance_append (F.feasible a)] at hShort
  simp only [walkDistance,add_zero] at hShort
  linarith only [hShort,strict_triangle_of_noncollinear hTurn]

/-- In a degenerate frame the cusp is a portal endpoint. The other
endpoint cannot be optimal because the new triangle supplies a strict
shortcut from the cusp to its opposite vertex. -/
theorem FunnelFrame.Paths.cusp_is_parent_of_empty_arm {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) {t v : Fin n} (G : FunnelFace P R root frame.leftTip frame.rightTip t)
    (hEmpty : h.leftTail = [] ∨ h.rightTail = []) (hv : v ≠ t)
    (hParent : F.paths t = F.paths v ++ [t]) : v = frame.cusp := by
  have hNe : frame.leftTip ≠ frame.rightTip := by
    intro he
    have hSign := G.negativeSide
    rw [he] at hSign
    simp [orient] at hSign
  have hPortal := G.split.edge_visible
  have hTree := h.portal_tree_edge G.generalPosition hNe hPortal hEmpty
  have hEnds := G.chosen_parent_endpoint_of_tree_portal hTree hv hParent
  rcases hEmpty with hl | hr
  · have hCus : frame.cusp = frame.leftTip := Option.some.inj (by
      simpa only [h.left_lines,hl,List.getLast?_singleton] using h.left_tip)
    rcases hEnds with hEnd | hEnd
    · exact hEnd.trans hCus.symm
    · subst v
      have hPath : F.paths frame.rightTip = F.paths frame.leftTip ++ h.rightTail := by
        rw [← hCus]
        exact h.right_path
      have hTurn : orient (P.pt frame.leftTip) (P.pt t) (P.pt frame.rightTip) ≠ 0 := by
        rw [orient_swap_last]
        exact neg_ne_zero.mpr G.negativeSide.ne
      exact (direct_child_cannot_minimize (visible_suffix_is_direct G.generalPosition hNe hPath hPortal)
        hParent G.visible_endpoints.1 hTurn).elim
  · have hCus : frame.cusp = frame.rightTip := Option.some.inj (by
      simpa only [h.right_lines,hr,List.getLast?_singleton] using h.right_tip)
    rcases hEnds with hEnd | hEnd
    · subst v
      have hPath : F.paths frame.leftTip = F.paths frame.rightTip ++ h.leftTail := by
        rw [← hCus]
        exact h.left_path
      have hReverse : Sees R (P.pt frame.rightTip) (P.pt frame.leftTip) := by
        rw [Sees,segment_symm]
        exact hPortal
      have hTurn : orient (P.pt frame.rightTip) (P.pt t) (P.pt frame.leftTip) ≠ 0 := by
        rw [← orient_cycle]
        exact G.negativeSide.ne
      exact (direct_child_cannot_minimize (visible_suffix_is_direct G.generalPosition hNe.symm hPath hReverse)
        hParent G.visible_endpoints.2 hTurn).elim
    · exact hEnd.trans hCus.symm

/-- Cutting a stored arm at a vertex factors the actual chosen root path
at that same vertex. -/
theorem split_tracked_arm {F : RootPaths P R root} {c tip v : Fin n} {whole tail : List (Fin n)}
    {rank : ℕ} (hWhole : whole = c :: tail) (hPath : F.paths tip = F.paths c ++ tail)
    (hAt : whole[rank]? = some v) :
    ∃ front suffix, whole.take rank ++ [v] = c :: front ∧ whole.drop rank = v :: suffix ∧
      tail = front ++ suffix ∧ F.paths v = F.paths c ++ front ∧ F.paths tip = F.paths v ++ suffix := by
  have hHead : (whole.drop rank).head? = some v := by
    rw [List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero]
    exact hAt
  obtain ⟨suffix,hSuffix⟩ := List.head?_eq_some_iff.mp hHead
  have hSplit : c :: tail = whole.take rank ++ v :: suffix := by
    rw [← hSuffix,List.take_append_drop,hWhole]
  cases hPrefix : whole.take rank with
  | nil =>
    have hPair := List.cons.inj (show c :: tail = v :: suffix by simpa [hPrefix] using hSplit)
    obtain ⟨hCv,hTail⟩ := hPair
    subst v
    subst tail
    exact ⟨[],suffix,by simp,hSuffix,rfl,by simp,hPath⟩
  | cons first front =>
    obtain ⟨hf,ht⟩ := List.cons.inj (show c :: tail = first :: (front ++ v :: suffix) by
      simpa only [hPrefix,List.cons_append] using hSplit)
    subst first
    have hFull : F.paths tip = (F.paths c ++ front) ++ v :: suffix := by rw [hPath,ht,List.append_assoc]
    have hAtV : F.paths v = F.paths c ++ (front ++ [v]) := by
      simpa only [List.append_assoc] using F.prefix_at_vertex hFull
    refine ⟨front ++ [v],suffix,by simp only [List.cons_append],hSuffix,?_,hAtV,?_⟩
    · simpa only [List.append_assoc,List.cons_append,List.nil_append] using ht
    · rw [hAtV,hPath,ht,List.append_assoc,List.append_assoc]
      rfl

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
