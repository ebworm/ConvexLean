import ConvexLean.StartWindows

/-! The geometric invariant of a start-selection round. The hitting pass
    supplies coverage of its chosen chains; this module proves the window
    and optimum-preservation part of Lemma 8.1. -/
noncomputable section
namespace ConvexLean.StartWindows

open ChainReplacement (Edge Increasing Feasible Hit reconstruct key lastSlope)
open Scan (Path)

variable {n : Nat}

def boundary (a b : Fin n) (lower upper : List (Fin n)) : List (Fin n) :=
  (a :: lower ++ [b]) ++ upper.reverse

structure Mark (n : Nat) where
  point : Fin n
  slope : ℝ

def HitsAt (P : Input n) (mark : Mark n) (es : List (Edge n)) (j : Nat) : Prop :=
  ∃ pre incoming outgoing post,
    es = pre ++ incoming :: outgoing :: post ∧ pre.length + 1 = j ∧
      incoming.2 = mark.point ∧ outgoing.1 = mark.point ∧
      key P incoming < (mark.slope : ℝ) ∧ (mark.slope : ChainReplacement.Threshold) < key P outgoing

def HitsInternal (P : Input n) (mark : Mark n) (es : List (Edge n)) : Prop := ∃ j, HitsAt P mark es j

private theorem vertices_split {a b : Fin n} {lower : List (Fin n)} {pre old post : List (Edge n)}
    (h : trail a (lower ++ [b]) = (pre ++ old) ++ post) :
    a :: lower ++ [b] = ((a :: pre.map Prod.snd) ++ old.map Prod.snd) ++ post.map Prod.snd := by
  have he := congrArg (List.map Prod.snd) h
  simp only [trail_destinations, List.map_append] at he
  exact congrArg (a :: ·) he

private theorem lastFrom_index {α : Type} (a : α) (xs : List α) :
    (a :: xs)[xs.length]? = some (lastFrom a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => simpa [lastFrom] using ih b

private theorem mark_vertex_at {a p : Fin n} {pre : List (Edge n)} {suffix : List (Fin n)}
    (hPre : Path a p pre) : ((a :: pre.map Prod.snd) ++ suffix)[pre.length]? = some p := by
  rw [List.getElem?_append_left (by simp)]
  have he := lastFrom_index a (pre.map Prod.snd)
  rw [List.length_map, (path_trail hPre).2] at he
  exact he

private theorem destination_index {a : Fin n} {pre old post : List (Edge n)} {e : Edge n} (he : e ∈ old) :
    ∃ k, pre.length ≤ k ∧ k ≤ pre.length + old.length ∧
      (((a :: pre.map Prod.snd) ++ old.map Prod.snd) ++ post.map Prod.snd)[k]? = some e.2 := by
  have hMem : e.2 ∈ old.map Prod.snd := List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hMem
  have hJ : j < old.length := by simpa using (List.getElem?_eq_some_iff.mp hj).choose
  let k := pre.length + 1 + j
  refine ⟨k, by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
  have hInside : k < ((a :: pre.map Prod.snd) ++ old.map Prod.snd).length := by
    simp only [List.length_append, List.length_cons, List.length_map]
    dsimp [k]
    omega
  have hPast : (a :: pre.map Prod.snd).length ≤ k := by simp [k]
  rw [List.getElem?_append_left hInside, List.getElem?_append_right hPast]
  simpa [k] using hj

private theorem joined_optimum {P : Input n} {a b : Fin n}
    {lower upper : List (Fin n)} {pre old post new : List (Edge n)}
    (hChains : StrictChains P a b lower upper) (hOptimal : Optimal P (boundary a b lower upper))
    (hAtLeast : 3 ≤ (boundary a b lower upper).length)
    (hEdges : trail a (lower ++ [b]) = (pre ++ old) ++ post)
    (hJoin : Increasing P a b ((pre ++ new) ++ post)) (hLen : new.length = old.length) :
    ∃ lower', trail a (lower' ++ [b]) = (pre ++ new) ++ post ∧ lower'.length = lower.length ∧
      StrictChains P a b lower' upper ∧ Optimal P (boundary a b lower' upper) := by
  have hLength : ((pre ++ new) ++ post).length = ((pre ++ old) ++ post).length := by simp [hLen]
  have hNonempty : (pre ++ new ++ post) ≠ [] := by
    intro hEmpty
    have hZero : (pre ++ old ++ post).length = 0 := by simpa [hEmpty] using hLength.symm
    rw [← hEdges] at hZero
    simp at hZero
  obtain ⟨lower', hNewEdges⟩ := path_middle hJoin.path hNonempty
  have hSame : lower'.length = lower.length := by
    rw [← hEdges, hNewEdges] at hLength
    simpa using hLength
  have hSorted := hJoin.vertex_order
  have hCCW := hJoin.vertex_ccw
  simp only [hNewEdges, trail_destinations] at hSorted hCCW
  have hChains' : StrictChains P a b lower' upper :=
    ⟨hSorted, hChains.upperSorted, hCCW, hChains.upperTurns⟩
  have hSize : (boundary a b lower' upper).length = (boundary a b lower upper).length := by simp [boundary, hSame]
  have hNewSize : 3 ≤ (boundary a b lower' upper).length := by simpa only [hSize] using hAtLeast
  have hNewOptimal : Optimal P (boundary a b lower' upper) := by
    refine ⟨hChains'.nodup_join, hChains'.ccw_join, hChains'.position_join hNewSize, ?_⟩
    intro s hs
    simpa only [hSize] using hOptimal.best s hs
  exact ⟨lower', hNewEdges.symm, hSame, hChains', hNewOptimal⟩

private theorem whole_increasing {P : Input n} {a b : Fin n}
    {lower upper : List (Fin n)} {pre old post : List (Edge n)}
    (hChains : StrictChains P a b lower upper)
    (hEdges : trail a (lower ++ [b]) = (pre ++ old) ++ post) :
    Increasing P a b ((pre ++ old) ++ post) := by
  rw [← hEdges]
  refine ⟨by simpa using trail_path a (lower ++ [b]), xSorted_trail hChains.lowerSorted, ?_⟩
  exact (trail_of_ccw hChains.lowerSorted hChains.lowerTurns).imp ChainReplacement.key_lt_key.mpr

/-- Splicing the chosen minimum preserves the cardinality and convexity
    of the optimum, as well as its entire upper arc. -/
theorem replace_optimum {P : Input n} {A : Finset (Fin n)} {a b p q : Fin n}
    {lower upper : List (Fin n)} {pre old post : List (Edge n)} {θ : ChainReplacement.Threshold}
    (hChains : StrictChains P a b lower upper) (hOptimal : Optimal P (boundary a b lower upper))
    (hAtLeast : 3 ≤ (boundary a b lower upper).length)
    (hEdges : trail a (lower ++ [b]) = (pre ++ old) ++ post)
    (hPre : Path a p pre) (hOld : Path p q old) (hPost : Path q b post)
    (hp : p ∈ A) (hAllowed : ∀ e ∈ old, e.2 ∈ A) (hit : Hit P θ pre old) :
    ∃ lower' new, reconstruct P A p θ old.length q = some new ∧ new.length = old.length ∧
      trail a (lower' ++ [b]) = (pre ++ new) ++ post ∧ lower'.length = lower.length ∧
      StrictChains P a b lower' upper ∧ Optimal P (boundary a b lower' upper) := by
  obtain ⟨new, hSelected, hLen, _, hJoin, _⟩ :=
    ChainReplacement.replace_at_mark (whole_increasing hChains hEdges) hPre hOld hPost hp hAllowed hit
  obtain ⟨lower', hEdges', hSame, hChains', hOpt'⟩ := joined_optimum hChains hOptimal hAtLeast hEdges hJoin hLen
  exact ⟨lower', new, hSelected, hLen, hEdges', hSame, hChains', hOpt'⟩

/-- A currently hit optimum survives one window round. The only hitting
    premise is that the next pool hits the chosen window chain. Geometry
    supplies its availability, the optimum after replacement, and the
    doubled interval of possible changes and of the new hit. -/
theorem preserve_round_using {P : Input n} (rank : Fin n → Nat) (nextMarks : List (Mark n))
    {i t width : Nat} {a b p q left right : Fin n} {θ : ℝ}
    {lower upper reference : List (Fin n)} {pre old post : List (Edge n)}
    (hChains : StrictChains P a b lower upper) (hOptimal : Optimal P (boundary a b lower upper))
    (hAtLeast : 3 ≤ (boundary a b lower upper).length)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → rank u ≤ rank v)
    (hEdges : trail a (lower ++ [b]) = (pre ++ old) ++ post)
    (hPre : Path a p pre) (hOld : Path p q old) (hPost : Path q b post)
    (hit : Hit P (θ : ℝ) pre old) (hSpan : old.length = t)
    (hAgree : AgreesOutside i t (a :: lower ++ [b]) reference)
    (hPos : 0 < i) (hPosHit : i ≤ pre.length) (hHitEnd : pre.length < i + t)
    (hLeft : reference[i - 1]? = some left) (hRight : reference[i + 2 * t]? = some right)
    (hWidth : 0 < width) (hDense : rank right ≤ rank left + width)
    (choose : Feasible P (window rank width p) p θ q old →
      ∃ new, new.length = old.length ∧ Feasible P (window rank width p) p θ q new ∧
        lastSlope P θ new ≤ lastSlope P θ old ∧ ∃ mark ∈ nextMarks, HitsInternal P mark new) :
    ∃ lower' mark j, mark ∈ nextMarks ∧ i ≤ j ∧ j < i + 2 * t ∧
      HitsAt P mark (trail a (lower' ++ [b])) j ∧ lower'.length = lower.length ∧
      StrictChains P a b lower' upper ∧ Optimal P (boundary a b lower' upper) ∧
      AgreesOutside i (2 * t) (a :: lower' ++ [b]) reference := by
  have hCur := vertices_split hEdges
  have hAtP : (a :: lower ++ [b])[pre.length]? = some p := by
    rw [hCur, List.append_assoc]
    exact mark_vertex_at hPre
  have hRanked : (a :: lower ++ [b]).Pairwise fun u v => rank u ≤ rank v :=
    hChains.lowerSorted.imp fun hlt => hRank _ _ hlt
  have hWindow : ∀ e ∈ old, e.2 ∈ window rank width p := by
    intro e he
    obtain ⟨k, hLo, hHi, hAtE⟩ := destination_index (a := a) (pre := pre) (post := post) he
    have hAtZ : (a :: lower ++ [b])[k]? = some e.2 := by rw [hCur]; exact hAtE
    rw [hSpan] at hHi
    exact piece_in_window rank hAgree hRanked hPos hPosHit hHitEnd hLo hHi hAtP hAtZ
      hLeft hRight hWidth hDense
  have hp : p ∈ window rank width p := mem_window_of_span rank hWidth le_rfl (by omega)
  have hWhole := whole_increasing hChains hEdges
  have hFeasible := ChainReplacement.feasible_of_hit hWhole hOld hp hWindow hit
  obtain ⟨new, hLen, hNew, hMin, hNext⟩ := choose hFeasible
  have hJoin := ChainReplacement.join_replacement hWhole hPre hPost hit hNew hMin
  obtain ⟨lower', hNewEdges, hSame, hStrict', hOpt'⟩ :=
    joined_optimum hChains hOptimal hAtLeast hEdges hJoin hLen
  obtain ⟨mark, hSelected, k, before, incoming, outgoing, after, hNewHit, hk, hIncoming, hOutgoing,
    hThetaIn, hThetaOut⟩ := hNext
  have hK : k < t := by
    have hh := congrArg List.length hNewHit
    simp [hLen, hSpan] at hh
    omega
  let j := pre.length + k
  have hLoc := internal_next_position hPosHit hHitEnd hK
  have hHit' : HitsAt P mark (trail a (lower' ++ [b])) j := by
    refine ⟨pre ++ before, incoming, outgoing, after ++ post, ?_, ?_, hIncoming, hOutgoing,
      hThetaIn, hThetaOut⟩
    · rw [hNewEdges, hNewHit]
      simp [List.append_assoc]
    · simp only [j, List.length_append]
      omega
  have hReplaced : AgreesOutside i (2 * t) (a :: lower' ++ [b]) reference := by
    rw [vertices_split hNewEdges]
    have hAgree' := hCur ▸ hAgree
    have hLen' : (new.map Prod.snd).length = (old.map Prod.snd).length := by simpa using hLen
    apply hAgree'.replace hLen'
    · simp only [List.length_cons, List.length_map]; omega
    · simp only [List.length_cons, List.length_map]; omega
  exact ⟨lower', mark, j, hSelected, hLoc.1, hLoc.2, hHit', hSame, hStrict', hOpt', hReplaced⟩

theorem preserve_round {P : Input n} (rank : Fin n → Nat) (nextMarks : List (Mark n))
    {i t width : Nat} {a b p q left right : Fin n} {θ : ℝ}
    {lower upper reference : List (Fin n)} {pre old post : List (Edge n)}
    (hChains : StrictChains P a b lower upper) (hOptimal : Optimal P (boundary a b lower upper))
    (hAtLeast : 3 ≤ (boundary a b lower upper).length)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → rank u ≤ rank v)
    (hEdges : trail a (lower ++ [b]) = (pre ++ old) ++ post)
    (hPre : Path a p pre) (hOld : Path p q old) (hPost : Path q b post)
    (hit : Hit P (θ : ℝ) pre old) (hSpan : old.length = t)
    (hAgree : AgreesOutside i t (a :: lower ++ [b]) reference)
    (hPos : 0 < i) (hPosHit : i ≤ pre.length) (hHitEnd : pre.length < i + t)
    (hLeft : reference[i - 1]? = some left) (hRight : reference[i + 2 * t]? = some right)
    (hWidth : 0 < width) (hDense : rank right ≤ rank left + width)
    (hitsPool : ∀ new, reconstruct P (window rank width p) p θ t q = some new →
      ∃ mark ∈ nextMarks, HitsInternal P mark new) :
    ∃ lower' mark j, mark ∈ nextMarks ∧ i ≤ j ∧ j < i + 2 * t ∧
      HitsAt P mark (trail a (lower' ++ [b])) j ∧ lower'.length = lower.length ∧
      StrictChains P a b lower' upper ∧ Optimal P (boundary a b lower' upper) ∧
      AgreesOutside i (2 * t) (a :: lower' ++ [b]) reference := by
  apply preserve_round_using rank nextMarks hChains hOptimal hAtLeast hRank hEdges hPre hOld hPost
    hit hSpan hAgree hPos hPosHit hHitEnd hLeft hRight hWidth hDense
  intro hf
  obtain ⟨chosen, hc, hMin⟩ := (ChainReplacement.layer_spec P _ p θ old.length q).2 old rfl hf
  obtain ⟨new, hReconstruct, hLen, hNew, hLast⟩ := ChainReplacement.reconstruct_spec P _ p θ _ q chosen hc
  exact ⟨new, hLen, hNew, hLast ▸ hMin, hitsPool new (by simpa [hSpan] using hReconstruct)⟩

end ConvexLean.StartWindows
