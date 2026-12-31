import ConvexLean.PolygonShortestWalks
import ConvexLean.PolygonGeodesicUnique

/-! Construct exact parent pointers from an original polygon by dense relaxation. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem path_length_finite {root : Fin n} {xs : List (Fin n)} (h : (root :: xs).Nodup) : xs.length ≤ n := by
  classical
  have hCard := Finset.card_le_univ (s := (root :: xs).toFinset)
  rw [List.toFinset_card_of_nodup h, Fintype.card_fin, List.length_cons] at hCard
  omega

theorem shortestWalkTable_exact (sight : SightTable P R) {target : Fin n} (reference : RootPaths P R target)
    (hUnique : SimpleGeodesicsUnique P R) (source : Fin n) :
    ∃ w, (shortestWalkTable sight target n).out[source.val] = some w ∧
      w.path = (target :: reference.paths source).reverse.tail := by
  let expected := (target :: reference.paths source).reverse.tail
  have hExpected : VertexWalk P R source target expected := vertexWalk_reverse (reference.feasible source)
  have hSimple : (source :: expected).Nodup := vertexWalk_reverse_nodup (reference.feasible source) (reference.nodup source)
  have hOpt := minimum_walk_reverse (reference.feasible source) (reference.shortest source)
  let table := (shortestWalkTable sight target n).out
  have hTable := shortestWalkTable_correct sight target n
  obtain ⟨w, hw, hKey⟩ := hTable.least source expected hExpected (path_length_finite hSimple)
  obtain ⟨hWalk, hScore, hLen⟩ := hTable.sound source w hw
  have hWOpt : ∀ ys, VertexWalk P R source target ys → walkDistance P source w.path ≤ walkDistance P source ys := by
    intro ys hy
    rw [hScore] at hKey
    have hDistance : walkDistance P source w.path ≤ walkDistance P source expected :=
      (Prod.Lex.toLex_le_toLex'.mp hKey).1
    exact hDistance.trans (hOpt ys hy)
  have hWNo : (source :: w.path).Nodup := by
    obtain ⟨simplified, hWalkS, hNoS, hSub, hShort⟩ := simple_vertexWalk_of_walk hWalk
    have hDist := hShort.antisymm (hWOpt simplified hWalkS)
    obtain ⟨other, hOther, hLeast⟩ := hTable.least source simplified hWalkS (hSub.length_le.trans hLen)
    rw [hw] at hOther
    obtain rfl := Option.some.inj hOther
    rw [hScore] at hLeast
    have hLen' : w.path.length ≤ simplified.length :=
      (Prod.Lex.toLex_le_toLex'.mp hLeast).2 hDist.symm
    have hEq : simplified = w.path := hSub.eq_of_length (hSub.length_le.antisymm hLen')
    exact hEq ▸ hNoS
  exact ⟨w, hw, hUnique source target w.path expected hWalk hExpected hWNo hSimple hWOpt hOpt⟩

def directShortestPathTree (S : PolygonSides P R) (F : FanModel P R) (root : Fin n) : Counted (Vector (Option (Fin n)) n) :=
  let sight := prepareSightTable S F
  let table := shortestWalkTable sight.out root n
  let parents := Vector.ofFn fun v : Fin n => table.out[v.val].bind (fun w => w.path.head?)
  ⟨parents, sight.steps + table.steps + 12 * n + 8⟩

theorem directShortestPathTree_correct (S : PolygonSides P R) (F : FanModel P R) {root : Fin n}
    (reference : RootPaths P R root) (hUnique : SimpleGeodesicsUnique P R) (v : Fin n) :
    (directShortestPathTree S F root).out[v.val] = (root :: reference.paths v).reverse.tail.head? := by
  obtain ⟨w, hw, hPath⟩ := shortestWalkTable_exact (prepareSightTable S F).out reference hUnique v
  simp [directShortestPathTree, hw, hPath]

theorem directShortestPathTree_steps (S : PolygonSides P R) (F : FanModel P R) (root : Fin n) :
    (directShortestPathTree S F root).steps ≤ 500 * (n + 1) ^ 3 := by
  have hSight := prepareSightTable_steps S F
  have hTable := shortestWalkTable_steps (prepareSightTable S F).out root n
  change (prepareSightTable S F).steps + (shortestWalkTable (prepareSightTable S F).out root n).steps +
    12 * n + 8 ≤ _
  rw [hTable]
  have hRest : n * ((48 * n + 16) * n + 8 * n + 12) + 16 * n + 4 + 12 * n + 8 ≤ 200 * (n + 1) ^ 3 := by
    ring_nf
    omega
  omega

theorem directShortestPathTree_verified (S : PolygonSides P R) (F : FanModel P R)
    (B : S.CyclicBoundary) (order : BoundaryOrder n) (hNext : ∀ p, order.next p = B.next p)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (root : Fin n) :
    let reference := RootPaths.ofSimplePolygon B order hNext hLeft hCompact F.exterior F.generalPosition root
    let tree := directShortestPathTree S F root
    (∀ v : Fin n, tree.out[v.val] = (root :: reference.paths v).reverse.tail.head?) ∧ tree.steps ≤ 500 * (n + 1) ^ 3 := by
  exact ⟨directShortestPathTree_correct S F _
    (simple_geodesics_unique_in_polygon S hLeft hCompact F.exterior F.generalPosition), directShortestPathTree_steps S F root⟩

end
end ConvexLean.PolygonVisibility.ParentJournal
