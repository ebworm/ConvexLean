import ConvexLean.PolygonMonotoneHelperTransition

/-! The geometric chord corresponding to each actual diagonal emission. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

structure SweepChord (B : S.CyclicBoundary) where
  lower : Fin n
  upper : Fin n
  start : Fin n
  finish : Fin n
  geometry : HelperChord P R B.next lower upper start finish

def SweepChord.ends {B : S.CyclicBoundary} (d : SweepChord B) : Fin n × Fin n := (d.finish,d.start)

def SweepChord.arc {B : S.CyclicBoundary} (d : SweepChord B) : Set Point := openSegment ℝ (P.pt d.start) (P.pt d.finish)

structure SweepEmission {B : S.CyclicBoundary} (b : Fin n) (state : SweepState n) (d : SweepChord B) : Prop where
  finish_here : d.finish = b
  was_active : d.lower ∈ state.active.lines
  uses_helper : ∃ helper, state.helpers.get d.lower = some helper ∧ d.start = helper.vertex
  retires_or_queries : B.next d.lower = b ∨ queriedSide P B.next b (monotoneVertexKind P B.next b) state = some d.lower

private theorem helperDiagonal_certified {B : S.CyclicBoundary} {a b e f : Fin n} {state : SweepState n}
    {helper : Helper n} (h : StoredHelper B a b e f state helper)
    (he : e ∈ state.active.lines)
    (hTouch : B.next e = b ∨ queriedSide P B.next b (monotoneVertexKind P B.next b) state = some e)
    (hWall : lowerHeight P B.next e (P.pt b).1 ≤ (P.pt b).2 ∧ (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1)
    (all : Bool) (hStrict : all = true →
      lowerHeight P B.next e (P.pt b).1 < (P.pt b).2 ∧ (P.pt b).2 < lowerHeight P B.next f (P.pt b).1) :
    ∃ batch : List (SweepChord B), batch.map SweepChord.ends = helperDiagonal state b e all ∧
      batch.length ≤ 1 ∧ ∀ d ∈ batch, d.lower = e ∧ SweepEmission b state d := by
  by_cases hEmit : (all || helper.kind == MonotoneVertexKind.merge) = true
  · have hStarts : helper.kind = .merge ∨
        (lowerHeight P B.next e (P.pt b).1 < (P.pt b).2 ∧ (P.pt b).2 < lowerHeight P B.next f (P.pt b).1) := by
      cases hAll : all with
      | false => exact Or.inl (by simpa [hAll] using hEmit)
      | true => exact Or.inr (hStrict hAll)
    let chord : SweepChord B := ⟨e,f,helper.vertex,b,h.chord hWall hStarts⟩
    refine ⟨[chord],by simp [SweepChord.ends,chord,helperDiagonal,h.stored,hEmit],by simp,?_⟩
    intro d hd
    have hD := List.mem_singleton.mp hd
    subst d
    exact ⟨rfl,⟨rfl,he,⟨helper,h.stored,rfl⟩,hTouch⟩⟩
  · refine ⟨[],by simp [helperDiagonal,h.stored,hEmit],by simp,?_⟩
    simp

theorem ActiveHelperGeometry.emission {B : S.CyclicBoundary} {a b : Fin n} {state : SweepState n}
    (h : ActiveHelperGeometry B a b state) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active) :
    ∃ batch : List (SweepChord B),
      batch.map SweepChord.ends ++ state.diagonals = (sweepVertex P B.next b (monotoneVertexKind P B.next b) state).out.diagonals ∧
      batch.Pairwise (fun d c => d.lower ≠ c.lower) ∧ ∀ d ∈ batch, SweepEmission b state d := by
  let kind := monotoneVertexKind P B.next b
  let p := B.next.symm b
  have hp : B.next p = b := B.next.apply_symm_apply b
  have hRetire : ∃ batch : List (SweepChord B),
      batch.map SweepChord.ends = (if (P.pt p).1 < (P.pt b).1 then helperDiagonal state b p false else []) ∧
      batch.length ≤ 1 ∧ ∀ d ∈ batch, d.lower = p ∧ SweepEmission b state d := by
    by_cases hP : (P.pt p).1 < (P.pt b).1
    · obtain ⟨f,helper,hHelper,hTop⟩ := h.retiring hStatus hP
      have hAt : lowerHeight P B.next p (P.pt b).1 = (P.pt b).2 := by
        simp only [lowerHeight,hp,height_right hP.ne']
      have he : p ∈ state.active.lines := (hStatus.2.2 p).mpr ⟨hP,by simp only [hp,le_rfl]⟩
      simpa only [ite_eq_left hP] using helperDiagonal_certified hHelper he (Or.inl hp) ⟨hAt.le,hTop⟩ false (by simp)
    · exact ⟨[],by simp [hP],by simp,by simp⟩
  obtain ⟨retired,hR,hRLen,hRAll⟩ := hRetire
  have hQuery : ∃ batch : List (SweepChord B),
      batch.map SweepChord.ends = (queriedSide P B.next b kind state).elim []
        (fun e => helperDiagonal state b e (kind == MonotoneVertexKind.split)) ∧
      batch.length ≤ 1 ∧ ∀ d ∈ batch, B.next d.lower ≠ b ∧ SweepEmission b state d := by
    cases hQ : queriedSide P B.next b kind state with
    | none => exact ⟨[],rfl,by simp,by simp⟩
    | some e =>
      obtain ⟨u,f,helper,hU,hEnd,hStored,hLow,hTop⟩ := h.query hLeft hCompact hGP hX hStatus
        (queriedSide_some_kind P B.next b kind state hQ)
      have hUE : u = e := Option.some.inj (hU.symm.trans hQ)
      subst u
      have he : e ∈ state.active.lines := (hStatus.2.2 e).mpr
        ⟨hStored.slab.lowerLeft.trans_lt hStored.slab.width,hStored.slab.lowerRight⟩
      have hStrict (hs : (kind == MonotoneVertexKind.split) = true) :
          lowerHeight P B.next e (P.pt b).1 < (P.pt b).2 ∧ (P.pt b).2 < lowerHeight P B.next f (P.pt b).1 := by
        let x := ((P.pt a).1+(P.pt b).1)/2
        have hx : x ∈ Set.Ioo (P.pt a).1 (P.pt b).1 := by
          constructor <;> dsimp [x] <;> linarith [hStored.slab.width]
        exact ⟨hLow,split_strictly_below_previous_upper B hGP hX hx.2 (hStored.slab.upper_spans hx) (beq_iff_eq.mp hs) hTop⟩
      obtain ⟨batch,hB,hLen,hAll⟩ :=
        helperDiagonal_certified hStored he (Or.inr hQ) ⟨hLow.le,hTop⟩ (kind == MonotoneVertexKind.split) hStrict
      exact ⟨batch,hB,hLen,fun d hd => ⟨(hAll d hd).1 ▸ hEnd,(hAll d hd).2⟩⟩
  obtain ⟨queried,hQ,hQLen,hQAll⟩ := hQuery
  have hSingle {l : List (SweepChord B)} (hl : l.length ≤ 1) : l.Pairwise (fun d c => d.lower ≠ c.lower) := by
    rcases l with _ | ⟨head,tail⟩
    · simp
    · have hEmpty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
      simp [hEmpty]
  refine ⟨queried ++ retired,?_,List.pairwise_append.mpr ⟨hSingle hQLen,hSingle hRLen,?_⟩,?_⟩
  · rw [sweepVertex_diagonals,List.map_append,hQ,hR]
  · intro d hd c hc heq
    exact (hQAll d hd).1 (by rw [heq,(hRAll c hc).1,hp])
  · intro d hd
    exact (List.mem_append.mp hd).elim (fun hq => (hQAll d hq).2) (fun hr => (hRAll d hr).2)

end
end ConvexLean.PolygonVisibility.MonotoneStatus
