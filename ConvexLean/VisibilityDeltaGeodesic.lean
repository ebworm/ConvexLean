import ConvexLean.VisibilityParentRuns
import ConvexLean.PolygonGeodesic

/-! A shortest-path map oracle certifies the one-hop interpretation of parent rows. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem euclideanDistance_comm (p q : Point) : euclideanDistance p q = euclideanDistance q p := by
  unfold euclideanDistance
  congr 1
  ring

private theorem reverse_tail_cons (u v : Fin n) (tail : List (Fin n)) :
    (u :: v :: tail).reverse.tail = (v :: tail).reverse.tail ++ [u] := by
  rw [List.reverse_cons,List.tail_append_of_ne_nil ((List.reverse_ne_nil_iff).mpr (by simp))]

theorem walk_reverse {E : Fin n → Fin n → Prop} (symm : ∀ {a b}, E a b → E b a)
    {a b : Fin n} {path : List (Fin n)} (h : PathRepresentation.Walk E a b path) :
    PathRepresentation.Walk E b a (a :: path).reverse.tail := by
  induction h with
  | nil => exact .nil _
  | @cons u v w tail hEdge _ ih =>
    rw [reverse_tail_cons]
    exact ih.append (.cons (symm hEdge) (.nil _))

theorem vertexWalk_reverse {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path) :
    VertexWalk P R b a (a :: path).reverse.tail := by
  apply walk_reverse (E := fun u v => Sees R (P.pt u) (P.pt v)) _ h
  intro u v huv
  rw [Sees,segment_symm]
  exact huv

theorem walkDistance_append {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs)
    (ys : List (Fin n)) : walkDistance P a (xs++ys) = walkDistance P a xs+walkDistance P b ys := by
  induction h with
  | nil => simp [walkDistance]
  | cons hEdge hTail ih => simp [walkDistance,ih,add_assoc]

theorem walkDistance_reverse {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path) :
    walkDistance P b (a :: path).reverse.tail = walkDistance P a path := by
  induction h with
  | nil => rfl
  | @cons u v w tail _ hTail ih =>
    rw [reverse_tail_cons,walkDistance_append (vertexWalk_reverse hTail),ih]
    simp only [walkDistance,add_zero]
    rw [euclideanDistance_comm (P.pt v) (P.pt u)]
    exact add_comm _ _

theorem minimum_walk_reverse {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path)
    (hMin : ∀ ys, VertexWalk P R a b ys → walkDistance P a path ≤ walkDistance P a ys) :
    ∀ ys, VertexWalk P R b a ys → walkDistance P b (a :: path).reverse.tail ≤ walkDistance P b ys := by
  intro ys hy
  rw [walkDistance_reverse h,← walkDistance_reverse hy]
  exact hMin _ (vertexWalk_reverse hy)

private theorem vertexWalk_last {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path) :
    (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

theorem vertexWalk_reverse_nodup {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path)
    (hSimple : (a :: path).Nodup) : (b :: (a :: path).reverse.tail).Nodup := by
  have hLast : (a :: path).reverse.head? = some b := by rw [List.head?_reverse, vertexWalk_last h]
  obtain ⟨rev,he⟩ := List.head?_eq_some_iff.mp hLast
  have hReversed := List.nodup_reverse.mpr hSimple
  rw [he] at hReversed ⊢
  exact hReversed

theorem minimum_walk_suffix {a b c : Fin n} {front tail : List (Fin n)} (h : VertexWalk P R a b front)
    (hMin : ∀ ys, VertexWalk P R a c ys → walkDistance P a (front++tail) ≤ walkDistance P a ys) :
    ∀ ys, VertexWalk P R b c ys → walkDistance P b tail ≤ walkDistance P b ys := by
  intro ys hy
  have hC := hMin (front++ys) (PathRepresentation.Walk.append h hy)
  rw [walkDistance_append h,walkDistance_append h] at hC
  exact (add_le_add_iff_left (walkDistance P a front)).mp hC

theorem minimum_walk_prefix {a b c : Fin n} {front tail : List (Fin n)} (hFront : VertexWalk P R a b front)
    (hTail : VertexWalk P R b c tail)
    (hMin : ∀ ys, VertexWalk P R a c ys → walkDistance P a (front++tail) ≤ walkDistance P a ys) :
    ∀ ys, VertexWalk P R a b ys → walkDistance P a front ≤ walkDistance P a ys := by
  intro ys hy
  have hC := hMin (ys++tail) (PathRepresentation.Walk.append hy hTail)
  rw [walkDistance_append hFront,walkDistance_append hy] at hC
  exact (add_le_add_iff_right (walkDistance P b tail)).mp hC

theorem vertexWalk_prefix {a b u : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs)
    (hu : u ∈ xs) : ∃ pre post, xs=pre++post ∧ pre≠[] ∧
      VertexWalk P R a u pre ∧ VertexWalk P R u b post := by
  induction h with
  | nil => simp at hu
  | @cons a b c tail hEdge hTail ih =>
    rcases List.mem_cons.mp hu with he | hu
    · subst u
      exact ⟨[b],tail,rfl,by simp,.cons hEdge (.nil _),hTail⟩
    · obtain ⟨pre,post,he,_,hPre,hPost⟩ := ih hu
      exact ⟨b::pre,post,congrArg (List.cons b) he,by simp,.cons hEdge hPre,hPost⟩

/-- Distances compare all feasible walks. Uniqueness concerns simple vertex paths,
since a stationary step can preserve the length of a walk. -/
structure RootPaths (P : Input n) (R : Set Point) (root : Fin n) where
  paths : Fin n → List (Fin n)
  feasible : ∀ v, VertexWalk P R root v (paths v)
  nodup : ∀ v, (root :: paths v).Nodup
  shortest : ∀ v xs, VertexWalk P R root v xs → walkDistance P root (paths v) ≤ walkDistance P root xs
  unique : ∀ v xs, VertexWalk P R root v xs →
    (root :: xs).Nodup →
    (∀ ys, VertexWalk P R root v ys → walkDistance P root xs ≤ walkDistance P root ys) → xs=paths v

theorem RootPaths.same_first_hop {root : Fin n} (F : RootPaths P R root) {a b : Fin n}
    (hb : b ∈ F.paths a) : (F.paths b).head? = (F.paths a).head? := by
  obtain ⟨pre,post,hSplit,hNon,hPre,hPost⟩ := vertexWalk_prefix (F.feasible a) hb
  have hMin := F.shortest a
  have hParts := F.nodup a
  rw [hSplit, ← List.cons_append] at hParts
  rw [hSplit] at hMin
  have hEq := F.unique b pre hPre hParts.of_append_left (minimum_walk_prefix hPre hPost hMin)
  rw [← hEq,hSplit]
  cases pre with
  | nil => exact (hNon rfl).elim
  | cons u tail => rfl

/-- The undirected edges that occur in the chosen shortest paths from the root. -/
def RootPaths.TreeEdge {root : Fin n} (F : RootPaths P R root) (a b : Fin n) : Prop :=
  ∃ t, [a,b] <:+: root :: F.paths t ∨ [b,a] <:+: root :: F.paths t

theorem RootPaths.treeEdge_symm {root : Fin n} (F : RootPaths P R root) {a b : Fin n}
    (h : F.TreeEdge a b) : F.TreeEdge b a := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, h.symm⟩

private theorem RootPaths.walk_edges_of_infix {root : Fin n} (F : RootPaths P R root)
    {a b : Fin n} {xs : List (Fin n)} (walk : VertexWalk P R a b xs)
    (t : Fin n) (inPath : a :: xs <:+: root :: F.paths t) :
    PathRepresentation.Walk F.TreeEdge a b xs := by
  induction walk with
  | nil => exact .nil _
  | @cons a b c tail _ _ ih =>
    have hHead : [a,b] <:+: a :: b :: tail := List.infix_append_left
    have hTail : b :: tail <:+: a :: b :: tail := List.infix_cons List.infix_rfl
    exact .cons ⟨t, Or.inl (hHead.trans inPath)⟩ (ih (hTail.trans inPath))

theorem RootPaths.walk_edges {root : Fin n} (F : RootPaths P R root) (t : Fin n) :
    PathRepresentation.Walk F.TreeEdge root t (F.paths t) :=
  F.walk_edges_of_infix (F.feasible t) t List.infix_rfl

theorem RootPaths.branch_connected {root : Fin n} (F : RootPaths P R root) {a b c : Fin n}
    (ha : (F.paths a).head? = some c) (hb : (F.paths b).head? = some c) :
    ∃ xs, PathRepresentation.Walk F.TreeEdge a b xs ∧ ∀ v ∈ a :: xs, (F.paths v).head? = some c := by
  obtain ⟨ta,hA⟩ := List.head?_eq_some_iff.mp ha
  obtain ⟨tb,hB⟩ := List.head?_eq_some_iff.mp hb
  have hWA := F.walk_edges a
  have hWB := F.walk_edges b
  rw [hA] at hWA
  rw [hB] at hWB
  cases hWA with
  | cons h₁ hTailA =>
    cases hWB with
    | cons h₂ hTailB =>
      refine ⟨(c::ta).reverse.tail++tb,(walk_reverse F.treeEdge_symm hTailA).append hTailB,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ha
      · rcases List.mem_append.mp hv with hR | hT
        · have hvA : v ∈ F.paths a := by
            rw [hA]
            exact List.mem_reverse.mp (List.mem_of_mem_tail hR)
          exact (F.same_first_hop hvA).trans ha
        · have hvB : v ∈ F.paths b := by rw [hB]; exact List.mem_cons_of_mem _ hT
          exact (F.same_first_hop hvB).trans hb

theorem parent_is_reversed_first_hop (a : Fin n) (path : List (Fin n)) :
    ((a :: path).dropLast).getLast? = ((a :: path).reverse.tail).head? := by
  rw [List.tail_reverse,List.head?_reverse]

structure Plan.GeodesicRows (T : Plan n) (P : Input n) (R : Set Point) : Prop where
  represented : ∀ s f, (s,f) ∈ T.trees → ∀ v, s ≠ v →
    ∃ path : List (Fin n), VertexWalk P R s v path ∧ (s :: path).Nodup ∧
      (∀ ys, VertexWalk P R s v ys → walkDistance P s path ≤ walkDistance P s ys) ∧
      (f v = some s ↔ path = [v])

theorem Plan.certified_of_geodesic_rows {T : Plan n} (hGP : Projection.GeneralPosition P)
    (hRows : T.GeodesicRows P R) : T.Certified P R := by
  constructor
  intro s f hs v hx
  have hNe : s ≠ v := fun he => hx.ne (by rw [he])
  obtain ⟨path,hPath,hNodup,hMin,hDirect⟩ := hRows.represented s f hs v hNe
  exact hDirect.trans (visible_iff_shortest_hop hNe hGP hPath hNodup hMin).symm

end ConvexLean.PolygonVisibility.ParentJournal
