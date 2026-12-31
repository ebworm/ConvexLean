import ConvexLean.PolygonVertexWalkForkTrace
import ConvexLean.PolygonGeodesicUnique

/-! A visible vertex walk in a compact hole-free polygon is determined by its
    endpoints if none of its internal corners admits a shortcut. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding (Trace)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def NoVertexShortcut (P : Input n) (R : Set Point) (path : List (Fin n)) : Prop :=
  ∀ {a v b : Fin n} {u w : Point}, [a,v,b] <:+: path →
    orient (P.pt a) (P.pt v) (P.pt b) ≠ 0 →
    u ∈ openSegment ℝ (P.pt a) (P.pt v) →
    w ∈ openSegment ℝ (P.pt v) (P.pt b) → ¬ Sees R u w

theorem NoVertexShortcut.of_infix {pre full : List (Fin n)}
    (h : NoVertexShortcut P R full) (hi : pre <:+: full) : NoVertexShortcut P R pre :=
  fun ht => h (ht.trans hi)

theorem NoVertexShortcut.snoc {path : List (Fin n)} {t : Fin n}
    (h : NoVertexShortcut P R path)
    (hLast : ∀ a v, (∃ pre, path = pre ++ [a,v]) →
      orient (P.pt a) (P.pt v) (P.pt t) ≠ 0 →
      ∀ u ∈ openSegment ℝ (P.pt a) (P.pt v),
      ∀ w ∈ openSegment ℝ (P.pt v) (P.pt t), ¬ Sees R u w) :
    NoVertexShortcut P R (path ++ [t]) := by
  intro a v b u w hTriple hTurn hu hw
  have hRev : [b,v,a] <:+: t :: path.reverse := by
    simpa [List.reverse_append] using hTriple.reverse
  rcases List.infix_cons_iff.mp hRev with hHead | hEarlier
  · obtain ⟨hT,hPrefix⟩ := List.cons_prefix_cons.mp hHead
    subst b
    obtain ⟨rest,hRest⟩ := hPrefix
    have hBefore : path = rest.reverse ++ [a,v] := by
      simpa [List.reverse_append] using (congrArg List.reverse hRest).symm
    exact hLast a v ⟨rest.reverse,hBefore⟩ hTurn u hu w hw
  · have hOld : [a,v,b] <:+: path := by simpa using hEarlier.reverse
    exact h hOld hTurn hu hw

theorem minimumVertexWalk_no_shortcut (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) {s t : Fin n} {path : List (Fin n)}
    (h : VertexWalk P R s t path) (hMin : MinimizesWalk P R s t path) :
    NoVertexShortcut P R (s :: path) := by
  intro a v b u w hTrip hTurn hu hw
  exact vertex_minimum_corner_cannot_shortcut S hLeft hCompact h hMin hTrip hTurn hu hw

theorem VertexWalkFork.no_fork_of_corner_optimality
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (F : VertexWalkFork P R) (hIn : ∀ v, P.pt v ∈ R)
    (hFirst : NoVertexShortcut P R (F.start :: F.first ++ [F.finish]))
    (hSecond : NoVertexShortcut P R (F.start :: F.second ++ [F.finish])) : False := by
  classical
  have hMemMiddle : ∃ v, v ∈ F.first ∨ v ∈ F.second := by
    cases hFirst : F.first with
    | cons v vs => exact ⟨v,Or.inl List.mem_cons_self⟩
    | nil =>
      cases hSecond : F.second with
      | cons v vs => exact ⟨v,Or.inr List.mem_cons_self⟩
      | nil => exact (F.different_first (by simp [hFirst,hSecond])).elim
  obtain ⟨c,hc⟩ := hMemMiddle
  have hEstablish {xs : List (Fin n)} (hN : (F.start :: xs ++ [F.finish]).Nodup) (hc : c ∈ xs) :
      F.start ≠ c ∧ F.finish ≠ c := by
    have hN' : ((F.start :: xs) ++ [F.finish]).Nodup := hN
    have hParts := List.nodup_append.mp hN'
    exact ⟨fun he => (List.nodup_cons.mp hParts.1).1 (he.symm ▸ hc),
      fun he => (hParts.2.2 c (List.mem_cons_of_mem _ hc) F.finish List.mem_cons_self) he.symm⟩
  have hDistC := hc.elim (hEstablish F.first_nodup) (hEstablish F.second_nodup)
  obtain ⟨T,hX,hStart,hFinish⟩ := exists_geodesicChart P (hGP _ _ _ F.different hDistC.1 hDistC.2)
  let Q := T.transform P
  let vertices := F.loopVertices.toFinset
  have hVertices : vertices.Nonempty := ⟨F.start,by simp [vertices,VertexWalkFork.loopVertices]⟩
  obtain ⟨v,hV,hMin⟩ := vertices.exists_min_image (fun a => (Q.pt a).1) hVertices
  have hcMem : c ∈ vertices := by
    apply List.mem_toFinset.mpr
    rcases hc with hl | hr
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hl))
    · exact List.mem_append_right _ (List.mem_reverse.mpr hr)
  have hvC := hMin c hcMem
  have hVStart : v ≠ F.start := fun he => (hvC.trans_lt hStart).ne (congrArg (fun p => (Q.pt p).1) he)
  have hVFinish : v ≠ F.finish := fun he => (hvC.trans_lt hFinish).ne (congrArg (fun p => (Q.pt p).1) he)
  have hvInterior : v ∈ F.first ∨ v ∈ F.second := by
    change v ∈ F.loopVertices.toFinset at hV
    simpa [VertexWalkFork.loopVertices,hVStart,hVFinish] using hV
  have hMinTrace (e : Fin n × Fin n) (he : e ∈ F.loopTrace.edges) (p : Fin n) (hp : p = e.1 ∨ p = e.2) :
      (Q.pt v).1 ≤ (Q.pt p).1 := by
    apply hMin
    rcases hp with rfl | rfl
    · exact List.mem_toFinset.mpr (F.loopTrace_endpoints he).1
    · exact List.mem_toFinset.mpr (F.loopTrace_endpoints he).2
  rcases hvInterior with hv | hv
  · obtain ⟨a,b,hTrip,ha,hb⟩ := F.left_middle_edges hv
    obtain ⟨u,hu,w,hw,hSee⟩ := Trace.exposed_vertex_shortcut F.loopTrace T hX hIn hCompact hOutside
      F.loopTrace_subset_region ha hb hMinTrace
    have hNo := List.Nodup.sublist hTrip.sublist F.first_nodup
    have ⟨h₁,h₂,h₃⟩ : a ≠ v ∧ a ≠ b ∧ v ≠ b := by
      simpa [List.nodup_cons,not_or,and_assoc] using hNo
    exact hFirst hTrip (hGP a v b h₁ h₂ h₃) hu hw hSee
  · obtain ⟨a,b,hTrip,hb,ha⟩ := F.right_middle_edges hv
    obtain ⟨w,hw,u,hu,hSee⟩ := Trace.exposed_vertex_shortcut F.loopTrace T hX hIn hCompact hOutside
      F.loopTrace_subset_region hb ha hMinTrace
    have hNo := List.Nodup.sublist hTrip.sublist F.second_nodup
    have ⟨h₁,h₂,h₃⟩ : a ≠ v ∧ a ≠ b ∧ v ≠ b := by
      simpa [List.nodup_cons,not_or,and_assoc] using hNo
    have hu' : u ∈ openSegment ℝ (P.pt a) (P.pt v) := by rwa [openSegment_symm]
    have hw' : w ∈ openSegment ℝ (P.pt v) (P.pt b) := by rwa [openSegment_symm]
    have hSee' : Sees R u w := by rwa [Sees,segment_symm]
    exact hSecond hTrip (hGP a v b h₁ h₂ h₃) hu' hw' hSee'

theorem simple_locally_taut_walks_unique (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hIn : ∀ v, P.pt v ∈ R)
    {s t : Fin n} {xs ys : List (Fin n)}
    (hX : VertexWalk P R s t xs) (hY : VertexWalk P R s t ys)
    (hNoX : (s :: xs).Nodup) (hNoY : (s :: ys).Nodup)
    (hTautX : NoVertexShortcut P R (s :: xs)) (hTautY : NoVertexShortcut P R (s :: ys)) : xs = ys := by
  by_contra hDifferent
  obtain ⟨F,hFirst,hSecond⟩ := vertexWalkFork_exists_with_subpaths hX hY hNoX hNoY hDifferent
  exact F.no_fork_of_corner_optimality hCompact hOutside hGP hIn
    (hTautX.of_infix hFirst) (hTautY.of_infix hSecond)

theorem RootPaths.append_path_of_no_shortcut {root v t : Fin n} (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hFresh : t ∉ root :: F.paths v) (hSee : Sees R (P.pt v) (P.pt t))
    (hTaut : NoVertexShortcut P R (root :: F.paths v ++ [t])) :
    F.paths t = F.paths v ++ [t] := by
  have hExtended : VertexWalk P R root t (F.paths v ++ [t]) :=
    (F.feasible v).append (.cons hSee (.nil _))
  have hSimple : (root :: (F.paths v ++ [t])).Nodup := by
    rw [← List.cons_append]
    exact List.nodup_append.mpr ⟨F.nodup v,by simp,
      fun x hx y hy he => hFresh ((he.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
  have hIn (w : Fin n) : P.pt w ∈ R := by
    simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices w)
  exact simple_locally_taut_walks_unique hCompact hOutside hGP hIn (F.feasible t) hExtended
    (F.nodup t) hSimple (minimumVertexWalk_no_shortcut S hLeft hCompact (F.feasible t) (F.shortest t)) hTaut

end

end ConvexLean.PolygonVisibility.ParentJournal
