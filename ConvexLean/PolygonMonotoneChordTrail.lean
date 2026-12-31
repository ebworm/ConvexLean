import ConvexLean.PolygonMonotoneSweepChords

/-! Chords from different helper sides occupy disjoint bands. Repeated uses
of the same helper side occupy successive horizontal intervals. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem SweepChord.horizontal_bounds {B : S.CyclicBoundary} (d : SweepChord B) {p : Point} (hp : p ∈ d.arc) :
    (P.pt d.start).1 < p.1 ∧ p.1 < (P.pt d.finish).1 := by
  obtain ⟨hL,hR,_,_⟩ := helperBand_chord_between d.geometry.start_in_band d.geometry.finish_in_band
    d.geometry.increasing d.geometry.strict_endpoint p hp
  exact ⟨hL,hR⟩

theorem SweepChord.disjoint_of_separated {B : S.CyclicBoundary} {d c : SweepChord B}
    (h : (P.pt c.finish).1 ≤ (P.pt d.start).1) : Disjoint d.arc c.arc := by
  refine Set.disjoint_left.mpr fun p hd hc => ?_
  exact ((d.horizontal_bounds hd).1.trans_le (c.horizontal_bounds hc).2.le).not_ge h

structure SweepChordTrail (B : S.CyclicBoundary) (state : SweepState n) (chords : List (SweepChord B)) : Prop where
  recorded : chords.map SweepChord.ends = state.diagonals
  disjoint : chords.Pairwise (fun d c => Disjoint d.arc c.arc)
  before_helper : ∀ e ∈ state.active.lines, ∀ h, state.helpers.get e = some h →
    ∀ d ∈ chords, d.lower = e → (P.pt d.finish).1 ≤ (P.pt h.vertex).1

theorem SweepChordTrail.add_batch {B : S.CyclicBoundary} {b : Fin n} {state : SweepState n}
    {old batch : List (SweepChord B)} (h : SweepChordTrail B state old)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hBefore : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active)
    (hPast : ∀ d ∈ old, (P.pt d.finish).1 ≤ (P.pt b).1)
    (hMap : batch.map SweepChord.ends ++ state.diagonals =
      (sweepVertex P B.next b (monotoneVertexKind P B.next b) state).out.diagonals)
    (hDistinct : batch.Pairwise (fun d c => d.lower ≠ c.lower))
    (hBatch : ∀ d ∈ batch, SweepEmission b state d) :
    SweepChordTrail B (sweepVertex P B.next b (monotoneVertexKind P B.next b) state).out (batch ++ old) ∧
      ∀ d ∈ batch ++ old, (P.pt d.finish).1 ≤ (P.pt b).1 := by
  let kind := monotoneVertexKind P B.next b
  let after := (sweepVertex P B.next b kind state).out
  have hAfter := (sweepVertex_status B hGP hX b kind state hBefore).1
  have hLatest (d : SweepChord B) (hd : d ∈ batch ++ old) : (P.pt d.finish).1 ≤ (P.pt b).1 := by
    rcases List.mem_append.mp hd with hn | ho
    · rw [(hBatch d hn).finish_here]
    · exact hPast d ho
  refine ⟨⟨by rwa [List.map_append,h.recorded],?_,?_⟩,hLatest⟩
  · apply List.pairwise_append.mpr
    refine ⟨?_,h.disjoint,?_⟩
    · apply List.Pairwise.imp _ hDistinct
      intro d c hNe
      exact HelperChord.disjoint_of_distinct_lower B hGP hX hNe d.geometry c.geometry
    · intro d hd c hc
      by_cases he : d.lower = c.lower
      · obtain ⟨helper,hValue,hStart⟩ := (hBatch d hd).uses_helper
        have hBound := h.before_helper d.lower (hBatch d hd).was_active helper hValue c hc he.symm
        exact SweepChord.disjoint_of_separated (hStart.symm ▸ hBound)
      · exact HelperChord.disjoint_of_distinct_lower B hGP hX he d.geometry c.geometry
  · intro e he helper hValue d hd hLower
    have heAfter := (hAfter.2.2 e).mp he
    change after.helpers.get e = some helper at hValue
    rw [sweepVertex_helpers] at hValue
    by_cases hChanged : (e = b ∧ (P.pt b).1 < (P.pt (B.next b)).1) ∨ queriedSide P B.next b kind state = some e
    · rw [ite_eq_left hChanged] at hValue
      exact (congrArg Helper.vertex (Option.some.inj hValue)) ▸ hLatest d hd
    · have hSame : state.helpers.get e = some helper := by rwa [ite_eq_right hChanged] at hValue
      obtain ⟨heBefore,hEnd⟩ := ((lowerActive_cross_vertex P B.next hX b e).mp heAfter).resolve_left
        (fun hLeft => hChanged (Or.inl hLeft))
      rcases List.mem_append.mp hd with hn | ho
      · have hTouch := (hBatch d hn).retires_or_queries
        rw [hLower] at hTouch
        exact (hTouch.elim hEnd (fun hQ => hChanged (Or.inr hQ))).elim
      · exact h.before_helper e ((hBefore.2.2 e).mpr heBefore) helper hSame d ho hLower

end
end ConvexLean.PolygonVisibility.MonotoneStatus
