import ConvexLean.ProjectionChain
import ConvexLean.ProjectionTerrain

/-! Global anchor coverage for the reduction to terrain cliques. -/
noncomputable section
namespace ConvexLean.Projection

variable {n : ℕ} {P : Input n} {p : Fin n}

theorem angular_of_anchored_ccw {qs : List (RightVertex P p)}
    (h : CCW P (p :: indices qs)) : Angular qs := by
  apply List.pairwise_of_forall_sublist
  intro a b hab
  exact (orient_anchor_pos_iff a.property b.property).mp
    (h p a b ((hab.map Subtype.val).cons_cons p))

theorem anchored_nodup_of_angular {qs : List (RightVertex P p)}
    (h : Angular qs) : (p :: indices qs).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, ?_⟩
  · intro hp
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hp
    exact q.property.ne' (congrArg (fun i => (P.pt i).1) hq)
  · have hn : qs.Nodup := h.imp (fun hlt he => hlt.ne (congrArg (fun i : RightVertex P p =>
      (terrainPoint P p i).1) he))
    exact hn.map Subtype.val_injective

/-- Every empty convex subset of polygon size occurs as a terrain clique
    at one of the original input indices. -/
theorem empty_subset_clique (P : Input n)
    (hx : Function.Injective fun i => (P.pt i).1) (hGP : GeneralPosition P)
    (s : Finset (Fin n)) (hEmpty : InEmptyConvexPosition P s) (hLen : 3 ≤ s.card) :
    ∃ (p : Fin n) (qs : List (RightVertex P p)),
      TerrainClique qs ∧ 2 ≤ qs.length ∧
        (p :: indices qs).toFinset = s ∧ (p :: indices qs).length = s.card := by
  obtain ⟨p, q, lower, upper, hCh, hSet⟩ := position_split_chains P s hx hEmpty.1 (by omega)
  let vertices := (lower ++ [q]) ++ upper.reverse
  have hRight : ∀ v ∈ vertices, (P.pt p).1 < (P.pt v).1 := by
    intro v hv
    rcases List.mem_append.mp hv with hLower | hUpper
    · exact (List.pairwise_cons.mp hCh.lowerSorted).1 v hLower
    · exact (List.pairwise_cons.mp hCh.upperSorted).1 v
        (List.mem_append_left [q] (List.mem_reverse.mp hUpper))
  let word : List (RightVertex P p) := vertices.attachWith _ hRight
  have hMap : indices word = vertices := List.attachWith_map_subtype_val hRight
  have hCCW : CCW P (p :: indices word) := by rw [hMap]; exact hCh.ccw_join
  have hn : (p :: indices word).Nodup := by rw [hMap]; exact hCh.nodup_join
  have hSet' : (p :: indices word).toFinset = s := by rw [hMap]; exact hSet
  have hLength : (p :: indices word).length = s.card := by
    rw [← List.toFinset_card_of_nodup hn, hSet']
  have hWordLen : 2 ≤ word.length := by
    simp only [List.length_cons, List.length_map] at hLength
    omega
  have hAng := angular_of_anchored_ccw hCCW
  have hPolygon : EmptyAnchoredPolygon word := ⟨hCCW, by rw [hSet']; exact hEmpty⟩
  exact ⟨p, word, (emptyAnchoredPolygon_iff_clique hGP hAng hWordLen).mp hPolygon,
    hWordLen, hSet', hLength⟩

end ConvexLean.Projection
