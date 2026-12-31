import ConvexLean.VisibilityDeltaGeodesic

/-! The two shortest paths bounding a funnel share a prefix and never merge
again after taking different branches. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

/-- A prefix of a chosen shortest path up to a specified vertex is the chosen
shortest path to that vertex. -/
theorem RootPaths.prefix_at_vertex (F : RootPaths P R root) {target v : Fin n}
    {pre post : List (Fin n)} (hSplit : F.paths target = pre ++ v :: post) :
    F.paths v = pre ++ [v] := by
  have hWalk := F.feasible target
  rw [hSplit] at hWalk
  obtain ⟨mid,hPre,hSuffix⟩ := Walk.append_iff.mp hWalk
  cases hSuffix with
  | cons hEdge hAfter =>
    have hFront : VertexWalk P R root v (pre ++ [v]) := hPre.append (.cons hEdge (.nil v))
    have hFull : F.paths target = (pre ++ [v]) ++ post := by simpa [List.append_assoc] using hSplit
    have hSimple := F.nodup target
    rw [hFull,← List.cons_append] at hSimple
    have hMinimum := F.shortest target
    rw [hFull] at hMinimum
    exact (F.unique v _ hFront hSimple.of_append_left
      (minimum_walk_prefix hFront hAfter hMinimum)).symm

/-- After the first different vertex in two chosen root paths, their remaining
vertices are disjoint. -/
theorem RootPaths.branches_are_disjoint (F : RootPaths P R root) {a b u v : Fin n}
    {pre left right : List (Fin n)} (hDifferent : u ≠ v)
    (hA : F.paths a = pre ++ u :: left) (hB : F.paths b = pre ++ v :: right) :
    ∀ x ∈ u :: left, x ∉ v :: right := by
  intro x hx hy
  obtain ⟨pl,sl,hLeft⟩ := List.mem_iff_append.mp hx
  obtain ⟨pr,sr,hRight⟩ := List.mem_iff_append.mp hy
  have hLeftSplit : F.paths a = (pre ++ pl) ++ x :: sl := by rw [hA,hLeft,List.append_assoc]
  have hRightSplit : F.paths b = (pre ++ pr) ++ x :: sr := by rw [hB,hRight,List.append_assoc]
  have hBoth := (F.prefix_at_vertex hLeftSplit).symm.trans (F.prefix_at_vertex hRightSplit)
  rw [List.append_assoc,List.append_assoc] at hBoth
  have hSame := List.append_cancel_left hBoth
  have hPre : pl = pr := List.append_cancel_right hSame
  have hHead (x y : Fin n) (front post tail : List (Fin n))
      (he : y :: tail = front ++ x :: post) : (front ++ [x]).head? = some y := by
    cases front with
    | nil => simpa using (congrArg List.head? he).symm
    | cons z zs => simpa using (congrArg List.head? he).symm
  have hU := hHead x u pl sl left hLeft
  have hV := hHead x v pr sr right hRight
  rw [hPre] at hU
  exact hDifferent (Option.some.inj (hU.symm.trans hV))

private theorem walk_last_vertex {a b : Fin n} {path : List (Fin n)}
    (h : VertexWalk P R a b path) : (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

theorem RootPaths.suffix_from_cusp (F : RootPaths P R root) {cusp target : Fin n}
    {arm : List (Fin n)} (hArm : F.paths target = F.paths cusp ++ arm) :
    VertexWalk P R cusp target arm := by
  have hTravel := F.feasible target
  rw [hArm] at hTravel
  obtain ⟨mid,hPre,hPost⟩ := Walk.append_iff.mp hTravel
  have hSame := (walk_last_vertex hPre).symm.trans (walk_last_vertex (F.feasible cusp))
  rw [Option.some.inj hSame] at hPost
  exact hPost

/-- The data of a genuine fork, with a nonempty side path to each portal endpoint. -/
structure FunnelBoundary (F : RootPaths P R root) (p q : Fin n) where
  cusp : Fin n
  u : Fin n
  v : Fin n
  left : List (Fin n)
  right : List (Fin n)
  different : u ≠ v
  left_path : F.paths p = F.paths cusp ++ u :: left
  right_path : F.paths q = F.paths cusp ++ v :: right
  portal : Sees R (P.pt p) (P.pt q)

namespace FunnelBoundary

variable {F : RootPaths P R root} {p q : Fin n}

def cycleVertices (B : FunnelBoundary F p q) : List (Fin n) :=
  (B.cusp :: B.u :: B.left) ++ (B.v :: B.right).reverse

theorem cycleVertices_nodup (B : FunnelBoundary F p q) : B.cycleVertices.Nodup := by
  have hCusp : B.cusp ∈ root :: F.paths B.cusp :=
    List.mem_of_getLast? (walk_last_vertex (F.feasible B.cusp))
  have hLeft : ((root :: F.paths B.cusp) ++ B.u :: B.left).Nodup := by
    simpa [B.left_path] using F.nodup p
  have hRight : ((root :: F.paths B.cusp) ++ B.v :: B.right).Nodup := by
    simpa [B.right_path] using F.nodup q
  have hA := List.nodup_append.mp hLeft
  have hB := List.nodup_append.mp hRight
  have hNoLeft : B.cusp ∉ B.u :: B.left := fun h => hA.2.2 _ hCusp _ h rfl
  have hNoRight : B.cusp ∉ B.v :: B.right := fun h => hB.2.2 _ hCusp _ h rfl
  have hSeparate := F.branches_are_disjoint B.different B.left_path B.right_path
  apply List.nodup_append.mpr
  refine ⟨List.nodup_cons.mpr ⟨hNoLeft,hA.2.1⟩,List.nodup_reverse.mpr hB.2.1,?_⟩
  intro a ha b hb he
  subst b
  have hb' := List.mem_reverse.mp hb
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hNoRight hb'
  · exact hSeparate a ha hb'

theorem cycleVertices_length (B : FunnelBoundary F p q) : 3 ≤ B.cycleVertices.length := by
  simp only [cycleVertices,List.length_append,List.length_cons,List.length_reverse]
  omega

/-- The two arms, the portal and the reverse right arm form a closed walk in
any region containing their segments. -/
theorem cycle_walk_of_arms (B : FunnelBoundary F p q) {region : Set Point}
    (hLeft : VertexWalk P region B.cusp p (B.u :: B.left))
    (hRight : VertexWalk P region B.cusp q (B.v :: B.right))
    (hPortal : Sees region (P.pt p) (P.pt q)) :
    VertexWalk P region B.cusp B.cusp ((B.u :: B.left) ++ (B.v :: B.right).reverse ++ [B.cusp]) := by
  have hBack := vertexWalk_reverse hRight
  have hHead : (B.cusp :: B.v :: B.right).reverse.head? = some q := by
    rw [List.head?_reverse,walk_last_vertex hRight]
  obtain ⟨trail,hTrail⟩ := List.head?_eq_some_iff.mp hHead
  have hRoute : VertexWalk P region B.cusp B.cusp
      ((B.u :: B.left) ++ q :: (B.cusp :: B.v :: B.right).reverse.tail) :=
    hLeft.append (.cons hPortal hBack)
  rw [hTrail, List.tail_cons] at hRoute
  have hEq : q :: trail = (B.v :: B.right).reverse ++ [B.cusp] := by
    simpa only [List.reverse_cons] using hTrail.symm
  simpa only [hEq,List.append_assoc] using hRoute

theorem cycle_walk (B : FunnelBoundary F p q) :
    VertexWalk P R B.cusp B.cusp ((B.u :: B.left) ++ (B.v :: B.right).reverse ++ [B.cusp]) :=
  B.cycle_walk_of_arms (F.suffix_from_cusp B.left_path) (F.suffix_from_cusp B.right_path) B.portal

end FunnelBoundary

end ConvexLean.PolygonVisibility.ParentJournal
