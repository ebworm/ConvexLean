import ConvexLean.PolygonFunnelChoiceList

/-! The counted two-arm selector returns the actual geodesic predecessor,
with a vertex rank in one of the two supplied persistent arms. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (Balanced size)
open MeetingTree (Tree)
open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root p q t : Fin n}

def FunnelChoice.Located (left right : Tree n) (cusp : Fin n) : FunnelChoice n → Prop
  | .left k v => left.lines[k]? = some v
  | .right k v => right.lines[k]? = some v
  | .cusp v => v = cusp

theorem twoArmCandidates_sound (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q)
    {left right : Tree n} (hLeft : Balanced P left) (hRight : Balanced P right)
    (hl : left.lines = B.leftArm) (hr : right.lines = B.rightArm)
    {row : FunnelChoice n} (hRow : row ∈ (twoArmCandidates P B.cusp B.u B.v p q t left right).out) :
    row.Located left right B.cusp ∧ row.vertex ∈ B.cycleVertices ∧
      Sees R (P.pt row.vertex) (P.pt t) := by
  have from_left {x : Fin n} (h : x ∈ B.leftArm) : x ∈ B.cycleVertices := List.mem_append_left _ h
  have from_right {x : Fin n} (h : x ∈ B.v :: B.right) : x ∈ B.cycleVertices :=
    List.mem_append_right _ (List.mem_reverse.mpr h)
  have from_tip {chain : Tree n} {x : Fin n} (hChain : Balanced P chain)
      (h : chain.lines.getLast? = some x) : chain.lines[size chain-1]? = some x := by
    rw [hChain.size_eq,← List.getLast?_eq_getElem?]
    exact h
  have hCusp := from_left (show B.cusp ∈ B.leftArm by simp [FunnelBoundary.leftArm])
  have hq : q ∈ B.cycleVertices := from_right B.right_tip_mem
  have hp : p ∈ B.cycleVertices := from_left (List.mem_of_getLast? B.leftArm_tip)
  have hpEnd : left.lines.getLast? = some p := by rw [hl]; exact B.leftArm_tip
  have hqEnd : right.lines.getLast? = some q := by rw [hr]; exact B.reflectedSwapped.leftArm_tip
  simp only [twoArmCandidates,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hRow
  rcases hRow with rfl | rfl | hC | hL | hR
  · exact ⟨from_tip hLeft hpEnd,hp,G.visible_endpoints.1⟩
  · exact ⟨from_tip hRight hqEnd,hq,G.visible_endpoints.2⟩
  · by_cases hTest : cuspCandidateTest P B.cusp B.u B.v p q t = true
    · have hEq : row = .cusp B.cusp := by simpa only [cuspChoice,ite_eq_left hTest,List.mem_singleton] using hC
      subst row
      obtain ⟨hIn,hOut,hCross⟩ := (cuspCandidateTest_correct _ _ _ _ _ _ _).mp hTest
      exact ⟨rfl,hCusp,G.visible_cusp B hIn hOut hCross⟩
    · simp only [cuspChoice,ite_eq_right hTest,List.not_mem_nil] at hC
  · obtain ⟨k,x,hOut,rfl⟩ := mem_optionalArmChoice.mp hL
    obtain ⟨hAt,hX,hSee⟩ := armTangentCandidate_sound G B hLeft hl hOut
    exact ⟨hAt,from_left hX,hSee⟩
  · obtain ⟨k,x,hOut,rfl⟩ := mem_optionalArmChoice.mp hR
    obtain ⟨hAt,hX,hSee⟩ := reflectedArmCandidate_sound G B hRight hr hOut
    have hCycle : x ∈ B.cycleVertices := (List.mem_cons.mp hX).elim (fun h => by rw [h]; exact hCusp) from_right
    exact ⟨hAt,hCycle,hSee⟩

theorem twoArmCandidates_complete (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q)
    {left right : Tree n} (hLeft : Balanced P left) (hRight : Balanced P right)
    (hl : left.lines = B.leftArm) (hr : right.lines = B.rightArm)
    {parent : Fin n} (hNe : parent ≠ t) (hParent : F.paths t = F.paths parent ++ [t]) :
    ∃ row ∈ (twoArmCandidates P B.cusp B.u B.v p q t left right).out, row.vertex = parent := by
  by_cases hP : parent = p
  · exact ⟨.left (size left-1) p,by simp [twoArmCandidates],hP.symm⟩
  by_cases hQ : parent = q
  · exact ⟨.right (size right-1) q,by simp [twoArmCandidates],hQ.symm⟩
  have hCycle := G.parent_mem_cycle B hNe hParent
  have hCross := G.chosen_parent_crosses B hNe hP hQ hParent
  rcases B.parent_position_of_mem hCycle hP hQ with hC | hL | hR
  · subst parent
    obtain ⟨z,hz,hPortal⟩ := hCross.intersection
    obtain ⟨hIn,hOut⟩ := G.cusp_parent_signs B hParent hz hPortal
    have hTest := (cuspCandidateTest_correct _ _ _ _ _ _ _).mpr ⟨hIn,hOut,hCross⟩
    exact ⟨.cusp B.cusp,by simp [twoArmCandidates,cuspChoice,hTest],rfl⟩
  · obtain ⟨a,b,pre,post,hSplit⟩ := hL
    have hList : left.lines = pre ++ a :: parent :: b :: post := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hl.trans hSplit.symm
    have hOut := armTangentCandidate_complete G B hLeft hl hList hParent hCross
    have hMem : FunnelChoice.left (pre.length+1) parent ∈
        optionalArmChoice .left (armTangentCandidate P B.cusp p q t left).out :=
      mem_optionalArmChoice.mpr ⟨_,_,hOut,rfl⟩
    exact ⟨.left (pre.length+1) parent,by simp [twoArmCandidates,hMem],rfl⟩
  · obtain ⟨a,b,pre,post,hSplit⟩ := hR
    have hList : right.lines = pre ++ a :: parent :: b :: post := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hr.trans hSplit.symm
    have hOut := reflectedArmCandidate_complete G B hRight hr hList hParent hCross
    have hMem : FunnelChoice.right (pre.length+1) parent ∈
        optionalArmChoice .right (reflectedArmCandidate P B.cusp p q t right).out :=
      mem_optionalArmChoice.mpr ⟨_,_,hOut,rfl⟩
    exact ⟨.right (pre.length+1) parent,by simp [twoArmCandidates,hMem],rfl⟩

private theorem vertex_in_support {a v : Fin n} {path : List (Fin n)} (h : v ∈ a :: path) :
    P.pt v ∈ vertexWalkSupport P a path := by
  induction path generalizing a with
  | nil => exact show P.pt v = P.pt a from congrArg P.pt (List.mem_singleton.mp h)
  | cons b rest ih =>
    rcases List.mem_cons.mp h with rfl | hTail
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (ih hTail)

private theorem vertex_walk_end {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs) :
    (a :: xs).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

/-- With correct stored distances along the current arms, a single
logarithmic selector call returns the actual parent and its position. -/
theorem selectTwoArmParent_verified (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q)
    {left right : Tree n} (hLeft : Balanced P left) (hRight : Balanced P right)
    (hl : left.lines = B.leftArm) (hr : right.lines = B.rightArm)
    (distance : Fin n → ℝ) (hDistance : ∀ x ∈ B.cycleVertices, distance x = walkDistance P root (F.paths x))
    {parent : Fin n} (hNe : parent ≠ t) (hParent : F.paths t = F.paths parent ++ [t]) :
    let result := selectTwoArmParent P B.cusp B.u B.v p q t left right distance
    (∃ row, result.out = some row ∧ row.vertex = parent ∧ row.Located left right B.cusp) ∧
      result.steps ≤ 608*n.log2+824 := by
  let choices := twoArmCandidates P B.cusp B.u B.v p q t left right
  let score := fun x => distance x+euclideanDistance (P.pt x) (P.pt t)
  have hLR := (List.nodup_append.mp B.cycleVertices_nodup)
  have hLeftSize := size_le_of_nodup hLeft (hl.symm ▸ hLR.1)
  have hRightNodup : B.rightArm.Nodup := (List.nodup_append.mp B.reflectedSwapped.cycleVertices_nodup).1
  have hRightSize := size_le_of_nodup hRight (hr.symm ▸ hRightNodup)
  have log_bound {s : ℕ} (hPos : 0 < s) (hLe : s ≤ n) : s.log2 ≤ n.log2 :=
    (Nat.le_log2 (hPos.trans_le hLe).ne').mpr ((Nat.log2_self_le hPos.ne').trans hLe)
  have hLeftPos : 0 < size left := by
    rw [hLeft.size_eq,hl]
    exact lt_of_lt_of_le (by decide : 0 < 2) B.leftArm_length_ge_two
  have hRightPos : 0 < size right := by
    rw [hRight.size_eq,hr]
    exact lt_of_lt_of_le (by decide : 0 < 2) B.reflectedSwapped.leftArm_length_ge_two
  have hLeftLog := log_bound hLeftPos hLeftSize
  have hRightLog := log_bound hRightPos hRightSize
  have hCost := selectTwoArmParent_steps hLeft hRight B.cusp B.u B.v p q t distance
  refine ⟨?_,by omega⟩
  obtain ⟨exactRow,hExact,hExactVertex⟩ := twoArmCandidates_complete G B hLeft hRight hl hr hNe hParent
  have hChoice := (minimumFunnelChoice_verified score choices.out).1
  change ∃ row, (minimumFunnelChoice score choices.out).out = some row ∧ row.vertex = parent ∧
    row.Located left right B.cusp
  cases hSelected : (minimumFunnelChoice score choices.out).out with
  | none =>
    have hEmpty : choices.out = [] := by simpa only [hSelected,MinimumFunnelChoice] using hChoice
    change exactRow ∈ choices.out at hExact
    rw [hEmpty] at hExact
    simp at hExact
  | some row =>
    have hSmall : row ∈ choices.out ∧ ∀ other ∈ choices.out, score row.vertex ≤ score other.vertex := by
      simpa only [hSelected,MinimumFunnelChoice] using hChoice
    obtain ⟨hLocation,hCycle,hVisible⟩ := twoArmCandidates_sound G B hLeft hRight hl hr hSmall.1
    have hExactCycle := G.parent_mem_cycle B hNe hParent
    have hAdd : VertexWalk P R root t (F.paths row.vertex ++ [t]) :=
      (F.feasible row.vertex).append (.cons hVisible (.nil _))
    have hTraceNear := B.trace_stays_near G.sides G.leftNeighborhood G.compact G.split G.rootNear
    have hVertexNear := hTraceNear (B.trace_support_of_mem_cycle hCycle)
    have hPathNear := F.support_stays_near G.sides G.leftNeighborhood G.compact G.split G.rootNear hVertexNear
    have hFresh : t ∉ root :: F.paths row.vertex :=
      fun h => G.target_not_near (hPathNear (vertex_in_support h))
    have hSimple : (root :: (F.paths row.vertex ++ [t])).Nodup := by
      rw [← List.cons_append]
      exact List.nodup_append.mpr ⟨F.nodup row.vertex,by simp,
        fun x hx y hy he => hFresh ((he.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
    have hBetter := hSmall.2 exactRow hExact
    change score row.vertex ≤ score exactRow.vertex at hBetter
    rw [hExactVertex] at hBetter
    change distance row.vertex + euclideanDistance (P.pt row.vertex) (P.pt t) ≤
      distance parent + euclideanDistance (P.pt parent) (P.pt t) at hBetter
    rw [hDistance _ hCycle,hDistance _ hExactCycle] at hBetter
    have hOpt : walkDistance P root (F.paths row.vertex ++ [t]) ≤ walkDistance P root (F.paths t) := by
      rw [hParent,walkDistance_append (F.feasible row.vertex),walkDistance_append (F.feasible parent)]
      simpa [walkDistance] using hBetter
    have hSame := F.unique t _ hAdd hSimple (fun ys hy => hOpt.trans (F.shortest t ys hy))
    rw [hParent] at hSame
    have hPrefix := List.append_cancel_right hSame
    have hLast := vertex_walk_end (F.feasible row.vertex)
    rw [hPrefix,vertex_walk_end (F.feasible parent)] at hLast
    exact ⟨row,rfl,(Option.some.inj hLast).symm,hLocation⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
