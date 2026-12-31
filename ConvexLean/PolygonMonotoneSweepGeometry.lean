import ConvexLean.PolygonMonotoneChordTrail

/-! The executed sweep emits a family of strict, noncrossing diagonals. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem sweepVertices_chord_trail (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (events : List (Fin n × MonotoneVertexKind)) (state : SweepState n) (a : Fin n) (old : List (SweepChord B))
    (hCols : consecutiveColumns P events)
    (hKinds : ∀ v kind, (v,kind) ∈ events → kind = monotoneVertexKind P B.next v)
    (hStatus : ∀ b kind, events.head? = some (b,kind) →
      StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active)
    (hHelpers : ∀ b kind, events.head? = some (b,kind) → ActiveHelperGeometry B a b state)
    (hPast : ∀ b kind, events.head? = some (b,kind) → ∀ d ∈ old, (P.pt d.finish).1 ≤ (P.pt b).1)
    (hTrail : SweepChordTrail B state old) :
    ∃ chords : List (SweepChord B), SweepChordTrail B (sweepVertices P B.next events state).out chords := by
  induction events generalizing a state old with
  | nil => exact ⟨old,hTrail⟩
  | cons event tail ih =>
    obtain ⟨b,kind⟩ := event
    have hKind := hKinds b kind List.mem_cons_self
    subst kind
    let kind := monotoneVertexKind P B.next b
    let after := (sweepVertex P B.next b kind state).out
    have hBefore := hStatus b kind rfl
    have hReady := hHelpers b kind rfl
    obtain ⟨batch,hMap,hDistinct,hEmit⟩ := hReady.emission hLeft hCompact hGP hX hBefore
    obtain ⟨hOut,hLast⟩ := hTrail.add_batch hGP hX hBefore (hPast b kind rfl) hMap hDistinct hEmit
    have hNext (c k) (hc : tail.head? = some (c,k)) :
        (P.pt b).1 < (P.pt c).1 ∧ ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1 := by
      cases tail with
      | nil => simp at hc
      | cons event rest =>
        have hEq : event = (c,k) := Option.some.inj hc
        subst event
        exact ⟨hCols.1,hCols.2.1⟩
    have hTailCols : consecutiveColumns P tail := by
      cases tail with
      | nil => trivial
      | cons event rest => exact hCols.2.2
    have hAfter := (sweepVertex_status B hGP hX b kind state hBefore).1
    exact ih after b (batch ++ old) hTailCols (fun c k h => hKinds c k (List.mem_cons_of_mem _ h))
      (fun c k hc => status_advance_to_next B hGP (hNext c k hc).1 (hNext c k hc).2 hAfter)
      (fun c k hc => hReady.advance hLeft hCompact hGP hX hBefore (hNext c k hc).1 (hNext c k hc).2)
      (fun c k hc d hd => (hLast d hd).trans (hNext c k hc).1.le) hOut

theorem prepareMonotoneDiagonals_chord_trail (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) :
    ∃ chords : List (SweepChord B), chords.map SweepChord.ends = (prepareMonotoneDiagonals P B.next).out ∧
      chords.Pairwise (fun d c => Disjoint d.arc c.arc) := by
  let events := (prepareMonotoneEvents P B.next).out
  obtain ⟨hPerm,hSorted,hKinds,_⟩ := prepareMonotoneEvents_verified P B.next hX
  have hAll (e : Fin n) : e ∈ events.map Prod.fst := hPerm.mem_iff.mpr (List.mem_finRange e)
  have hCols : consecutiveColumns P events := consecutive_of_complete P [] _ hSorted hAll
  cases hEvents : events with
  | nil =>
    refine ⟨[],?_,.nil⟩
    change [] = (sweepVertices P B.next events (SweepState.empty n)).out.diagonals
    rw [hEvents]
    rfl
  | cons head tail =>
    let empty := SweepState.empty n
    have hStart (b kind) (hb : events.head? = some (b,kind)) :
        StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 empty.active := by
      refine ⟨.nil,.nil,?_⟩
      intro e
      constructor
      · simp [empty,SweepState.empty,MeetingTree.Tree.lines]
      · intro he
        exfalso
        obtain ⟨event,hE,hLabel⟩ := List.mem_map.mp (hAll e)
        have hHead : head = (b,kind) := Option.some.inj (by simpa only [hEvents,List.head?_cons] using hb)
        subst head
        change events.Pairwise _ at hSorted
        rw [hEvents] at hE hSorted
        rcases List.mem_cons.mp hE with rfl | hTail
        · exact (lt_irrefl _) (hLabel.symm ▸ he.1)
        · exact ((List.pairwise_cons.mp hSorted).1 event hTail).not_gt (hLabel.symm ▸ he.1)
    have hHelpers (b : Fin n) : ActiveHelperGeometry B head.1 b empty := by
      simp [ActiveHelperGeometry,empty,SweepState.empty,MeetingTree.Tree.lines]
    have hEmpty : SweepChordTrail B empty [] := by
      exact ⟨rfl,.nil,by simp [empty,SweepState.empty,MeetingTree.Tree.lines]⟩
    obtain ⟨chords,hTrail⟩ := sweepVertices_chord_trail B hLeft hCompact hGP hX events empty head.1 []
      hCols hKinds hStart (fun b _ _ => hHelpers b) (by simp) hEmpty
    exact ⟨chords,hTrail.recorded,hTrail.disjoint⟩

theorem prepareMonotoneDiagonals_geometry (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) :
    let out := (prepareMonotoneDiagonals P B.next).out
    (∀ d ∈ out, (P.pt d.2).1 < (P.pt d.1).1 ∧ openSegment ℝ (P.pt d.1) (P.pt d.2) ⊆ interior R) ∧
      out.Pairwise (fun d c => Disjoint (openSegment ℝ (P.pt d.1) (P.pt d.2)) (openSegment ℝ (P.pt c.1) (P.pt c.2))) := by
  obtain ⟨chords,hMap,hDisjoint⟩ := prepareMonotoneDiagonals_chord_trail B hLeft hCompact hGP hX
  dsimp only
  rw [← hMap]
  constructor
  · intro d hd
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
    exact ⟨c.geometry.increasing,by simpa only [SweepChord.ends,openSegment_symm ℝ (P.pt c.finish) (P.pt c.start)]
      using c.geometry.open_inside⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hDisjoint
    intro d c h
    simpa only [SweepChord.ends,SweepChord.arc,openSegment_symm ℝ (P.pt d.finish) (P.pt d.start),
      openSegment_symm ℝ (P.pt c.finish) (P.pt c.start)] using h

end
end ConvexLean.PolygonVisibility.MonotoneStatus
