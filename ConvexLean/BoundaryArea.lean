import ConvexLean.PolygonArea
import ConvexLean.PrunedCounts

/-! Shoelace scores are independent of the first vertex of a positively
oriented boundary, including the anchor chosen by the closure theorem. -/

noncomputable section

namespace ConvexLean.PolygonArea

open Projection (GeneralPosition RightVertex TerrainClique indices angular_of_anchored_ccw
  clique_angular empty_subset_clique)

private theorem pathDet_append_singleton (a z : Point) (xs : List Point) :
    pathDet a (xs ++ [z]) = pathDet a xs + det (lastFrom a xs) z := by
  induction xs generalizing a with
  | nil => simp [pathDet, lastFrom]
  | cons b bs ih => simp [pathDet, lastFrom, ih, add_assoc]

private theorem area_rotate_head (a : Point) (xs : List Point) :
    twiceSignedArea (a :: xs) = twiceSignedArea (xs ++ [a]) := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    simp only [twiceSignedArea, pathDet, lastFrom, List.cons_append, pathDet_append_singleton,
      lastFrom_append_singleton]
    ring

theorem twiceSignedArea_append_comm (xs ys : List Point) :
    twiceSignedArea (xs ++ ys) = twiceSignedArea (ys ++ xs) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    calc
      _ = twiceSignedArea ((as ++ ys) ++ [a]) := area_rotate_head a (as ++ ys)
      _ = twiceSignedArea (as ++ (ys ++ [a])) := by rw [List.append_assoc]
      _ = twiceSignedArea ((ys ++ [a]) ++ as) := ih (ys ++ [a])
      _ = _ := by rw [List.append_assoc]; rfl

def boundaryScore {n : Nat} (P : Input n) (vs : List (Fin n)) : ℝ := twiceSignedArea (vs.map P.pt)

theorem boundaryScore_append_comm {n : Nat} (P : Input n) (vs ws : List (Fin n)) :
    boundaryScore P (vs ++ ws) = boundaryScore P (ws ++ vs) := by
  simp only [boundaryScore, List.map_append]
  exact twiceSignedArea_append_comm _ _

theorem boundary_is_anchored_word_set {n : Nat} (P : Input n) (hx : Function.Injective (fun i => (P.pt i).1))
    (hGP : GeneralPosition P) (vs : List (Fin n)) (hN : vs.Nodup) (hCCW : CCW P vs)
    (hLen : 3 ≤ vs.length) (hE : InEmptyConvexPosition P vs.toFinset) :
    ∃ (p : Fin n) (word : List (RightVertex P p)),
      TerrainClique word ∧ 2 ≤ word.length ∧ (p :: indices word).length = vs.length ∧
        (p :: indices word).toFinset = vs.toFinset ∧
        ∀ Q : Input n, boundaryScore Q vs = boundaryScore Q (p :: indices word) := by
  have hCard : vs.toFinset.card = vs.length := List.toFinset_card_of_nodup hN
  obtain ⟨p, word, hClique, hLong, hSet, hLength⟩ :=
    empty_subset_clique P hx hGP vs.toFinset hE (by rw [hCard]; exact hLen)
  have hp : p ∈ vs := by
    apply List.mem_toFinset.mp
    rw [← hSet]
    simp
  obtain ⟨pre, post, hSplit⟩ := List.mem_iff_append.mp hp
  let tail := post ++ pre
  have hRotCCW : CCW P (p :: tail) := ccw_append_comm (l := pre) (r := p :: post) (hSplit ▸ hCCW)
  have hPerm : List.Perm (pre ++ p :: post) ((p :: post) ++ pre) := List.perm_append_comm
  have hRotNo : (p :: tail).Nodup := hPerm.nodup_iff.mp (hSplit ▸ hN)
  have hRotSet : (p :: tail).toFinset = (p :: indices word).toFinset := by
    rw [hSet, hSplit]
    exact (List.toFinset_eq_of_perm _ _ hPerm).symm
  have hRight (z : Fin n) (hz : z ∈ tail) : (P.pt p).1 < (P.pt z).1 := by
    have hn : z ≠ p := fun he => (List.nodup_cons.mp hRotNo).1 (he ▸ hz)
    have hm : z ∈ (p :: tail).toFinset := List.mem_toFinset.mpr (List.mem_cons_of_mem _ hz)
    rw [hRotSet] at hm
    exact EmptyDagSolve.anchor_strict_left hm hn
  let rotated := tail.attachWith _ hRight
  have hIndices : indices rotated = tail := List.attachWith_map_subtype_val hRight
  have hCCW' : CCW P (p :: indices rotated) := by rwa [hIndices]
  have hSame := EmptyDagSolve.angular_word_set_eq hGP (angular_of_anchored_ccw hCCW')
    (clique_angular hClique) (by rwa [hIndices])
  refine ⟨p, word, hClique, hLong, hLength.trans hCard, hSet, ?_⟩
  intro Q
  have he : (p :: post) ++ pre = p :: indices word := by
    rw [← hSame, hIndices]; rfl
  rw [← he, ← boundaryScore_append_comm Q pre (p :: post), hSplit]

theorem boundary_is_anchored_word {n : Nat} (P : Input n) (hx : Function.Injective (fun i => (P.pt i).1))
    (hGP : GeneralPosition P) (vs : List (Fin n)) (hN : vs.Nodup) (hCCW : CCW P vs)
    (hLen : 3 ≤ vs.length) (hE : InEmptyConvexPosition P vs.toFinset) :
    ∃ (p : Fin n) (word : List (RightVertex P p)),
      TerrainClique word ∧ 2 ≤ word.length ∧ (p :: indices word).length = vs.length ∧
        ∀ Q : Input n, boundaryScore Q vs = boundaryScore Q (p :: indices word) := by
  obtain ⟨p, word, hClique, hLong, hLength, _, hArea⟩ := boundary_is_anchored_word_set P hx hGP vs hN hCCW hLen hE
  exact ⟨p, word, hClique, hLong, hLength, hArea⟩

end ConvexLean.PolygonArea
