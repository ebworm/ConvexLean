import ConvexLean.PolygonFunnelMapWalk

/-! Away from lines through pairs of polygon vertices, the exact
shortest-path map anchor is unique. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def QueryOffVertexLines (P : Input n) (x : Point) : Prop :=
  ∀ a b : Fin n, a ≠ b → orient (P.pt a) (P.pt b) x ≠ 0

def addQueryPoint (P : Input n) (x : Point) (hNew : x ∉ Set.range P.pt) : Input (n+1) where
  pt := Fin.lastCases x P.pt
  distinct := by
    intro a b he
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at he
        exact (hNew ⟨b,he.symm⟩).elim
    | cast a =>
      cases b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at he
        exact (hNew ⟨a,he⟩).elim
      | cast b =>
        simp only [Fin.lastCases_castSucc] at he
        exact congrArg Fin.castSucc (P.distinct he)

@[simp] theorem addQueryPoint_old (P : Input n) (x : Point) (hNew : x ∉ Set.range P.pt) (v : Fin n) :
    (addQueryPoint P x hNew).pt v.castSucc = P.pt v := by simp [addQueryPoint]

@[simp] theorem addQueryPoint_last (P : Input n) (x : Point) (hNew : x ∉ Set.range P.pt) :
    (addQueryPoint P x hNew).pt (Fin.last n) = x := by simp [addQueryPoint]

theorem addQueryPoint_generalPosition (hGP : Projection.GeneralPosition P) {x : Point}
    (hNew : x ∉ Set.range P.pt) (hLines : QueryOffVertexLines P x) :
    Projection.GeneralPosition (addQueryPoint P x hNew) := by
  intro a b c hab hac hbc
  cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> cases c using Fin.lastCases
  all_goals try first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim
  all_goals simp only [addQueryPoint_old,addQueryPoint_last]
  · rw [orient_cycle]
    exact hLines _ _ (fun h => hbc (congrArg Fin.castSucc h))
  · rw [orient_swap_last,neg_ne_zero]
    exact hLines _ _ (fun h => hac (congrArg Fin.castSucc h))
  · exact hLines _ _ (fun h => hab (congrArg Fin.castSucc h))
  · exact hGP _ _ _ (fun h => hab (congrArg Fin.castSucc h))
      (fun h => hac (congrArg Fin.castSucc h)) (fun h => hbc (congrArg Fin.castSucc h))

private theorem embedded_walk {x : Point} (hNew : x ∉ Set.range P.pt)
    {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs) :
    VertexWalk (addQueryPoint P x hNew) R a.castSucc b.castSucc (xs.map Fin.castSucc) := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (by simpa using step) ih

private theorem embedded_length {x : Point} (hNew : x ∉ Set.range P.pt) (a : Fin n) (xs : List (Fin n)) :
    walkDistance (addQueryPoint P x hNew) a.castSucc (xs.map Fin.castSucc) = walkDistance P a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih => simp [walkDistance,ih]

private theorem point_walk_of_vertices {m : ℕ} {Q : Input m} {a b : Fin m} {xs : List (Fin m)}
    (h : VertexWalk Q R a b xs) : PointWalk R (Q.pt a) (Q.pt b) (xs.map Q.pt) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

private theorem point_distance_of_map {m : ℕ} (Q : Input m) (a : Fin m) (xs : List (Fin m)) :
    pointWalkDistance (Q.pt a) (xs.map Q.pt) = walkDistance Q a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih => simp [pointWalkDistance,walkDistance,ih]

private theorem vertex_walk_terminal {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path) :
    (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

/-- An anchor gives a genuine minimum vertex walk in the enlarged
alphabet, with the query point as its last vertex. -/
theorem RootPaths.anchor_query_walk (F : RootPaths P R root) (S : PolygonSides P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) {x : Point} (hNew : x ∉ Set.range P.pt)
    {a : Fin n} (hAnchor : F.IsAnchor a x) :
    let Q := addQueryPoint P x hNew
    let xs := (F.paths a).map Fin.castSucc ++ [Fin.last n]
    VertexWalk Q R root.castSucc (Fin.last n) xs ∧ (root.castSucc :: xs).Nodup ∧
      walkDistance Q root.castSucc xs = F.anchorScore a x ∧ MinimizesWalk Q R root.castSucc (Fin.last n) xs := by
  let Q := addQueryPoint P x hNew
  let xs := (F.paths a).map Fin.castSucc ++ [Fin.last n]
  have hVis : Sees R (Q.pt a.castSucc) (Q.pt (Fin.last n)) := by simpa [Q] using hAnchor.1
  have hWalk : VertexWalk Q R root.castSucc (Fin.last n) xs :=
    (embedded_walk hNew (F.feasible a)).append (.cons hVis (.nil _))
  have hLen : walkDistance Q root.castSucc xs = F.anchorScore a x := by
    change walkDistance Q root.castSucc ((F.paths a).map Fin.castSucc ++ [Fin.last n]) = _
    rw [walkDistance_append (embedded_walk hNew (F.feasible a)) [Fin.last n],embedded_length]
    simp [walkDistance,RootPaths.anchorScore]
  have hInjective : Function.Injective (Fin.castSucc : Fin n → Fin (n+1)) :=
    fun _ _ he => Fin.ext (congrArg (fun k : Fin (n+1) => k.val) he)
  have hSimple : (root.castSucc :: xs).Nodup := by
    change (((root :: F.paths a).map Fin.castSucc) ++ [Fin.last n]).Nodup
    refine List.nodup_append.mpr ⟨(F.nodup a).map hInjective,by simp,?_⟩
    intro i hi j hj he
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp hi
    have hEq := congrArg Fin.val (he.trans (List.mem_singleton.mp hj))
    have hLt := old.isLt
    change old.val = n at hEq
    omega
  refine ⟨hWalk,hSimple,hLen,?_⟩
  intro ys hy
  have hRootIn : Q.pt root.castSucc ∈ R := by
    simpa only [Q,addQueryPoint_old,S.closed.closure_eq] using frontier_subset_closure (S.vertices root)
  obtain ⟨g,hG⟩ := travel_of_pointWalk (point_walk_of_vertices hy) hRootIn
  rw [point_distance_of_map] at hG
  have hRoute : Travel R (P.pt root) x (walkDistance Q root.castSucc ys) g := by
    simpa only [Q,addQueryPoint_old,addQueryPoint_last] using hG
  rw [hLen]
  exact F.anchor_lower_bound S hLeft hCompact hAnchor hRoute

theorem RootPaths.anchors_unique_off_vertex_lines (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    {x : Point} (hNew : x ∉ Set.range P.pt) (hLines : QueryOffVertexLines P x) {a b : Fin n}
    (ha : F.IsAnchor a x) (hb : F.IsAnchor b x) : a = b := by
  let Q := addQueryPoint P x hNew
  have hVertices : Set.range P.pt ⊆ Set.range Q.pt := by
    rintro _ ⟨v,rfl⟩
    exact ⟨v.castSucc,addQueryPoint_old P x hNew v⟩
  have hOldIn (v : Fin n) : P.pt v ∈ R := by
    simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices v)
  have hIn (v : Fin (n+1)) : Q.pt v ∈ R := by
    cases v using Fin.lastCases with
    | last => simpa only [Q,addQueryPoint_last] using (ha.1 (right_mem_segment ℝ (P.pt a) x))
    | cast v => simpa only [Q,addQueryPoint_old] using hOldIn v
  have hInjective : Function.Injective (Fin.castSucc : Fin n → Fin (n+1)) :=
    fun _ _ he => Fin.ext (congrArg (fun k : Fin (n+1) => k.val) he)
  obtain ⟨haWalk,haSimple,_,haMin⟩ := F.anchor_query_walk S hLeft hCompact hNew ha
  obtain ⟨hbWalk,hbSimple,_,hbMin⟩ := F.anchor_query_walk S hLeft hCompact hNew hb
  have hUnique := extended_simple_geodesics_unique S hLeft hCompact hOutside hVertices hIn
    (addQueryPoint_generalPosition hGP hNew hLines)
  have hSame := hUnique _ _ _ _ haWalk hbWalk haSimple hbSimple haMin hbMin
  have hMapped : (F.paths a).map Fin.castSucc = (F.paths b).map Fin.castSucc := List.append_cancel_right hSame
  have hPaths := List.map_injective_iff.mpr hInjective hMapped
  have hEnd := vertex_walk_terminal (F.feasible a)
  rw [hPaths,vertex_walk_terminal (F.feasible b)] at hEnd
  exact (Option.some.inj hEnd).symm

end

end ConvexLean.PolygonVisibility.ParentJournal
