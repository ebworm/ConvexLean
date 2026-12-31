import ConvexLean.EmptyTriangleSparsePolygons
import ConvexLean.PrunedCounts

/-! Exact size counts at one supplied angular anchor, including the map
    from distinct angular words to distinct original vertex sets. -/
namespace ConvexLean.EmptyTriangleSparseLayer

open Cost (Counted)
open Projection (RightVertex GeneralPosition indices terrainPoint)
open EmptyTriangleQueues (report)
open EmptyTriangleQueueGeometry (terrain_rules report_anchor_rate anchoredEmptyPairs)
open RaySearch (Terrain)

variable {n : Nat}

structure AnchorInput (P : Input n) (p : Fin n) where
  size : Nat
  vertex : Fin size ≃ RightVertex P p
  ranked : StrictMono fun i => (terrainPoint P p (vertex i)).1
  turn : Turn size
  turn_correct : ∀ a b c, turn a b c = true ↔ 0 < orient (P.pt (vertex a).val) (P.pt (vertex b).val) (P.pt (vertex c).val)

variable {P : Input n} {p : Fin n}

noncomputable def AnchorInput.terrain (A : AnchorInput P p) : Terrain (Fin A.size) :=
  ⟨fun i => terrainPoint P p (A.vertex i), A.ranked⟩

private theorem AnchorInput.terrainTurn (A : AnchorInput P p) (a b c : Fin A.size) :
    A.turn a b c = true ↔ 0 < orient (A.terrain.pt a) (A.terrain.pt b) (A.terrain.pt c) :=
  (A.turn_correct a b c).trans
    (Projection.orient_project_pos_iff (A.vertex a).property (A.vertex b).property (A.vertex c).property).symm

def AnchorInput.runSizes (A : AnchorInput P p) (cap : Nat) : Counted SizeRun :=
  let graph := report A.turn
  let values := sized graph.out A.turn cap
  ⟨values.out,graph.steps+values.steps+4⟩

private def vertices (A : AnchorInput P p) (word : List (Fin A.size)) : Finset (Fin n) :=
  (p :: indices (word.map A.vertex)).toFinset

noncomputable def anchoredPolygons (P : Input n) (p : Fin n) (sz : Nat) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.powerset.filter fun s => s.card = sz ∧ InEmptyConvexPosition P s ∧ p ∈ s ∧
    ∀ q ∈ s, (P.pt p).1 ≤ (P.pt q).1

private theorem canonical_angular (A : AnchorInput P p) (word : List (Fin A.size)) (k : Nat)
    (h : word ∈ polygonWords (report A.turn).out A.turn k) :
    word.Pairwise (· < ·) ∧ Projection.Angular (word.map A.vertex) ∧ word.length = k+2 := by
  obtain ⟨hlen,hWalk⟩ := (mem_polygonWords A.terrain A.turn A.terrainTurn k word).mp h
  have hClique := (left_turn_walk_iff_clique A.terrain A.turn A.terrainTurn word).mp hWalk
  have hRank := hClique.imp (fun hVisible => hVisible.1)
  exact ⟨hRank,List.pairwise_map.mpr (hRank.imp (fun hLt => A.ranked hLt)),hlen⟩

private theorem vertices_nodup (A : AnchorInput P p) (hGP : GeneralPosition P) (k : Nat) :
    ((polygonWords (report A.turn).out A.turn k).map (vertices A)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (polygonWords_nodup (terrain_rules A.terrain A.turn A.terrainTurn) k)
  intro xs ys hx hy hNe he
  have hX := (canonical_angular A xs k hx).2.1
  have hY := (canonical_angular A ys k hy).2.1
  have hSame := EmptyDagSolve.angular_word_set_eq hGP hX hY he
  exact hNe (List.map_injective_iff.mpr A.vertex.injective hSame)

private theorem vertices_cover (A : AnchorInput P p) (hGP : GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (k : Nat) :
    ((polygonWords (report A.turn).out A.turn k).map (vertices A)).toFinset = anchoredPolygons P p (k+3) := by
  classical
  ext s
  simp only [List.mem_toFinset,List.mem_map,anchoredPolygons,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨word,hw,rfl⟩
    obtain ⟨hSorted,hAng,hlen⟩ := canonical_angular A word k hw
    have hWalk := ((mem_polygonWords A.terrain A.turn A.terrainTurn k word).mp hw).2
    have hEmpty := (left_turn_walk_iff_empty_anchored P p hGP A.vertex A.ranked A.turn A.turn_correct
      word hSorted (by omega)).mp hWalk
    have hNd := Projection.anchored_nodup_of_angular hAng
    refine ⟨?_,hEmpty.2,by simp [vertices],?_⟩
    · rw [vertices,List.toFinset_card_of_nodup hNd]
      simp [hlen]
    · intro q hq
      rw [vertices,List.mem_toFinset,List.mem_cons] at hq
      rcases hq with rfl | hRight
      · exact le_rfl
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hRight
        exact v.property.le
  · rintro ⟨hCard,hEmpty,hp,hMinimum⟩
    obtain ⟨q,qs,hClique,hLen,hSet,hSize⟩ := Projection.empty_subset_clique P hx hGP s hEmpty (by omega)
    have hQ : q ∈ s := hSet ▸ (List.mem_toFinset.mpr List.mem_cons_self)
    have he : p = q := by
      rw [← hSet,List.mem_toFinset,List.mem_cons] at hp
      rcases hp with hEq | hRight
      · exact hEq
      · obtain ⟨v,_,hv⟩ := List.mem_map.mp hRight
        exact ((hv ▸ v.property).not_ge (hMinimum q hQ)).elim
    subst q
    let word := qs.map A.vertex.symm
    have hLabels : word.map A.vertex = qs := by simp [word,List.map_map,Function.comp_def]
    have hAng := Projection.clique_angular hClique
    have hRank : word.Pairwise (· < ·) := by
      apply List.pairwise_map.mpr
      apply hAng.imp
      intro a b hab
      apply A.ranked.lt_iff_lt.mp
      simpa using hab
    have hLength : word.length = k+2 := by
      simp only [List.length_cons,List.length_map] at hSize
      simp [word]
      omega
    have hWalk := (left_turn_walk_iff_empty_anchored P p hGP A.vertex A.ranked A.turn A.turn_correct
      word hRank (by omega)).mpr (by rw [hLabels]; exact (Projection.emptyAnchoredPolygon_iff_clique hGP hAng hLen).mpr hClique)
    exact ⟨word,(mem_polygonWords A.terrain A.turn A.terrainTurn k word).mpr ⟨hLength,hWalk⟩,
      by unfold vertices; rw [hLabels]; exact hSet⟩

theorem AnchorInput.runSizes_correct (A : AnchorInput P p) (hGP : GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (cap k : Nat) (hk : k ≤ cap) :
    (A.runSizes cap).out.totals[cap-k]?.getD 0 = (anchoredPolygons P p (k+3)).card := by
  have hOrder := terrain_ordered_tests A.terrain A.turn A.terrainTurn
  rw [show (A.runSizes cap).out = (sized (report A.turn).out A.turn cap).out by rfl,
    reported_sized_words A.turn hOrder cap k hk]
  have hEq := congrArg Finset.card (vertices_cover A hGP hx k)
  rw [List.toFinset_card_of_nodup (vertices_nodup A hGP k),List.length_map] at hEq
  exact hEq

theorem AnchorInput.runSizes_rate (A : AnchorInput P p) (hGP : GeneralPosition P) (cap : Nat) :
    let triangles := (anchoredEmptyPairs P p A.vertex).card
    (A.runSizes cap).steps ≤ 128*triangles+64*A.size+24+(cap+1)*(72*triangles+48*A.size+24) := by
  have hReport := report_anchor_rate P p hGP A.vertex A.ranked A.turn A.turn_correct
  have hCount := reported_sized_rate A.turn (terrain_ordered_tests A.terrain A.turn A.terrainTurn) cap
  change (sized (report A.turn).out A.turn cap).steps ≤ _ at hCount
  rw [hReport.1] at hCount
  have hWork := Nat.add_le_add_right (Nat.add_le_add hReport.2 hCount) 4
  simp only [runSizes]
  omega

noncomputable def anchoredAllPolygons (P : Input n) (p : Fin n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.powerset.filter fun s => 3 ≤ s.card ∧ InEmptyConvexPosition P s ∧ p ∈ s ∧
    ∀ q ∈ s, (P.pt p).1 ≤ (P.pt q).1

private theorem mem_anchoredAllPolygons (P : Input n) (p : Fin n) (s : Finset (Fin n)) :
    s ∈ anchoredAllPolygons P p ↔ ∃ k, s ∈ anchoredPolygons P p (k+3) := by
  classical
  simp only [anchoredAllPolygons,anchoredPolygons,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨hCard,hEmpty,hP,hMin⟩
    exact ⟨s.card-3,by omega,hEmpty,hP,hMin⟩
  · rintro ⟨k,hCard,hEmpty,hP,hMin⟩
    exact ⟨by omega,hEmpty,hP,hMin⟩

def AnchorInput.runTotal (A : AnchorInput P p) : Counted Nat :=
  let graph := report A.turn
  let value := total graph.out A.turn
  ⟨value.out,graph.steps+value.steps+4⟩

theorem AnchorInput.runTotal_correct (A : AnchorInput P p) (hGP : GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) : A.runTotal.out = (anchoredAllPolygons P p).card := by
  let ws := allPolygonWords (report A.turn).out A.turn
  have hUnique : (ws.map (vertices A)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (allPolygonWords_nodup (terrain_rules A.terrain A.turn A.terrainTurn))
    intro xs ys hxw hyw hNe he
    obtain ⟨kx,hxk⟩ := (mem_allPolygonWords _ _ xs).mp hxw
    obtain ⟨ky,hyk⟩ := (mem_allPolygonWords _ _ ys).mp hyw
    have hX := (canonical_angular A xs kx hxk).2.1
    have hY := (canonical_angular A ys ky hyk).2.1
    have hSame := EmptyDagSolve.angular_word_set_eq hGP hX hY he
    exact hNe (List.map_injective_iff.mpr A.vertex.injective hSame)
  have hSets : (ws.map (vertices A)).toFinset = anchoredAllPolygons P p := by
    classical
    ext s
    rw [mem_anchoredAllPolygons]
    simp_rw [← vertices_cover A hGP hx,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨word,hw,he⟩
      obtain ⟨k,hk⟩ := (mem_allPolygonWords _ _ word).mp hw
      exact ⟨k,word,hk,he⟩
    · rintro ⟨k,word,hw,he⟩
      exact ⟨word,(mem_allPolygonWords _ _ word).mpr ⟨k,hw⟩,he⟩
  have hCount := congrArg Finset.card hSets
  rw [List.toFinset_card_of_nodup hUnique,List.length_map] at hCount
  exact (reported_total_polygonWords A.turn (terrain_ordered_tests A.terrain A.turn A.terrainTurn)).trans hCount

theorem AnchorInput.runTotal_rate (A : AnchorInput P p) (hGP : GeneralPosition P) :
    A.runTotal.steps ≤ 200*(anchoredEmptyPairs P p A.vertex).card+120*A.size+44 := by
  have hReport := report_anchor_rate P p hGP A.vertex A.ranked A.turn A.turn_correct
  have hCount := reported_total_rate A.turn (terrain_ordered_tests A.terrain A.turn A.terrainTurn)
  change (total (report A.turn).out A.turn).steps ≤ _ at hCount
  rw [hReport.1] at hCount
  simp only [runTotal]
  omega

end ConvexLean.EmptyTriangleSparseLayer
