import ConvexLean.EmptyTriangleSparseLayer
import ConvexLean.EmptyTriangleQueueGeometry

/-! On the actual geometric incidence rows, accepted outgoing edges form
    an expanding prefix as the descending incoming edges are visited. -/
namespace ConvexLean.EmptyTriangleSparseLayer

open EmptyTriangleQueues
open EmptyTriangleQueueGeometry
open RaySearch (Terrain)

variable {n : Nat}

theorem terrain_ordered_tests (T : Terrain (Fin n)) (turn : Turn n)
    (hTurn : ∀ a b c, turn a b c = true ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c)) :
    OrderedTests (report turn).out turn := by
  let s := (report turn).out
  have hExact := report_terrain_exact T turn hTurn
  have hIn (b : Fin n) (a : Incidence n) (ha : a ∈ s.incoming.get b) : T.Visible a.1 b :=
    (hExact _ _).mp (incoming_edge_mem turn (id := a.2) (by simpa using ha))
  have hOut (b : Fin n) (c : Incidence n) (hc : c ∈ s.outgoing.get b) : T.Visible b c.1 :=
    (hExact _ _).mp (outgoing_edge_mem turn (id := c.2) (by simpa using hc))
  refine ⟨?_,?_⟩
  · intro b
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp (report_incoming_reverse_order (terrain_rules T turn hTurn) b))
    intro a a' ha ha' hEarlier c hPass
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hPass ⊢
    exact ⟨hPass.1, (hTurn _ _ _).mpr (visible_predecessor_turn_prefix T hEarlier (hIn b a' ha')
      (hIn b a ha) hPass.1 ((hTurn _ _ _).mp hPass.2))⟩
  · intro b a ha
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp (report_outgoing_reverse_order turn b))
    intro c c' hc hc' hEarlier hPass
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hPass ⊢
    have hAB := T.x_strict (hIn b a ha).1
    have hBC := (hOut b c hc).1
    have hBC' := (hOut b c' hc').1
    have hFirst := (orient_pos_iff_slope_lt hAB (T.x_strict hBC')).mp ((hTurn _ _ _).mp hPass.2)
    have hSecond := (hOut b c hc).2 c'.1 hBC' hEarlier
    exact ⟨hBC, (hTurn _ _ _).mpr ((orient_pos_iff_slope_lt hAB (T.x_strict hBC)).mpr (hFirst.trans hSecond))⟩

theorem anchored_layer_rate {m : Nat} (P : Input n) (p : Fin n) (hGP : Projection.GeneralPosition P)
    (v : Fin m ≃ Projection.RightVertex P p)
    (hRank : StrictMono fun i => (Projection.terrainPoint P p (v i)).1) (turn : Turn m)
    (hTurn : ∀ a b c, turn a b c = true ↔ 0 < orient (P.pt (v a).val) (P.pt (v b).val) (P.pt (v c).val))
    (previous : Array Nat) (base : Nat) :
    (layer (report turn).out turn previous base).steps ≤ 64*(anchoredEmptyPairs P p v).card+36*m+12 := by
  let T : Terrain (Fin m) := ⟨fun i => Projection.terrainPoint P p (v i), hRank⟩
  have hCmp (a b c : Fin m) : turn a b c = true ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c) :=
    (hTurn a b c).trans (Projection.orient_project_pos_iff (v a).property (v b).property (v c).property).symm
  have hRate := reported_layer_rate turn (terrain_ordered_tests T turn hCmp) previous base
  exact (report_anchor_rate P p hGP v hRank turn hTurn).1 ▸ hRate

/-- Consecutive visibility edges with a strict left turn at each middle vertex. -/
def LeftTurnWalk (T : Terrain (Fin n)) (turn : Turn n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | [a,b] => T.Visible a b
  | a::b::c::rest => T.Visible a b ∧ turn a b c = true ∧ LeftTurnWalk T turn (b::c::rest)

theorem left_turn_walk_iff_clique (T : Terrain (Fin n)) (turn : Turn n)
    (hTurn : ∀ a b c, turn a b c = true ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c)) (word : List (Fin n)) :
    LeftTurnWalk T turn word ↔ word.Pairwise T.Visible := by
  let G : OrderedGraph (Fin n) := ⟨T.Visible, fun h => h.1⟩
  have hRules := terrain_rules T turn hTurn
  have hCap : G.Capped := fun {a b c d} => hRules.cap a b c d
  suffices h : LeftTurnWalk T turn word ↔ G.LocalClique word from h.trans (G.localClique_iff_clique hCap word)
  induction word with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      cases rest with
      | nil => rfl
      | cons c tail =>
        change (T.Visible a b ∧ turn a b c = true ∧ LeftTurnWalk T turn (b::c::tail)) ↔
          (T.Visible a b ∧ T.Visible a c ∧ G.LocalClique (b::c::tail))
        rw [ih]
        constructor
        · rintro ⟨hab,hLeft,hTail⟩
          have hClique := (G.localClique_iff_clique hCap _).mp hTail
          have hBC := (List.pairwise_cons.mp hClique).1 c List.mem_cons_self
          exact ⟨hab,hRules.combine a b c hab hBC hLeft,hTail⟩
        · rintro ⟨hab,hac,hTail⟩
          have hClique := (G.localClique_iff_clique hCap _).mp hTail
          have hBC := (List.pairwise_cons.mp hClique).1 c List.mem_cons_self
          have hBelow := (T.visible_iff_chord.mp hac).2 b hab.1 hBC.1
          have hLeft : 0 < orient (T.pt a) (T.pt b) (T.pt c) := by
            rw [orient_swap_last]
            exact neg_pos.mpr ((orient_neg_iff_below (T.x_strict hac.1)).mpr hBelow)
          exact ⟨hab,(hTurn a b c).mpr hLeft,hTail⟩

theorem left_turn_walk_iff_empty_anchored {m : Nat} (P : Input n) (p : Fin n)
    (hGP : Projection.GeneralPosition P) (v : Fin m ≃ Projection.RightVertex P p)
    (hRank : StrictMono fun i => (Projection.terrainPoint P p (v i)).1) (turn : Turn m)
    (hTurn : ∀ a b c, turn a b c = true ↔ 0 < orient (P.pt (v a).val) (P.pt (v b).val) (P.pt (v c).val))
    (word : List (Fin m)) (hWord : word.Pairwise (· < ·)) (hLength : 2 ≤ word.length) :
    LeftTurnWalk (⟨fun i => Projection.terrainPoint P p (v i), hRank⟩ : Terrain (Fin m)) turn word ↔
      Projection.EmptyAnchoredPolygon (word.map v) := by
  let T : Terrain (Fin m) := ⟨fun i => Projection.terrainPoint P p (v i), hRank⟩
  have hCmp (a b c : Fin m) : turn a b c = true ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c) :=
    (hTurn a b c).trans (Projection.orient_project_pos_iff (v a).property (v b).property (v c).property).symm
  have hAng : Projection.Angular (word.map v) := by
    unfold Projection.Angular
    exact List.pairwise_map.mpr (hWord.imp (fun hLt => hRank hLt))
  have hPair (a b : Fin m) : T.Visible a b ↔ Projection.Visible P p (v a) (v b) := by
    rw [Terrain.visible_iff_chord]
    constructor
    · rintro ⟨hab,hBelow⟩
      refine ⟨hRank hab,?_⟩
      intro z haz hzb
      obtain ⟨k,rfl⟩ := v.surjective z
      exact hBelow k (hRank.lt_iff_lt.mp haz) (hRank.lt_iff_lt.mp hzb)
    · rintro ⟨hab,hBelow⟩
      exact ⟨hRank.lt_iff_lt.mp hab, fun z haz hzb => hBelow (v z) (hRank haz) (hRank hzb)⟩
  change LeftTurnWalk T turn word ↔ _
  rw [left_turn_walk_iff_clique T turn hCmp, Projection.emptyAnchoredPolygon_iff_clique hGP hAng (by simpa)]
  exact (List.Pairwise.iff hPair).trans List.pairwise_map.symm

end ConvexLean.EmptyTriangleSparseLayer
