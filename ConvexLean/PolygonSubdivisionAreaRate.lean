import ConvexLean.PolygonSubdivisionSpatialArea

/-! Count the distinct subdivision edges among the visible pairs. This
eliminates the auxiliary graph size from the area algorithm's bound. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open HalfEdge FunnelTraversal FanPrepare
open scoped Topology
noncomputable section

variable {n g : ℕ} {P : Input n} {R : Set Point} {edges : Edges n g}

private theorem subdivision_dart_visible {model : LoopRegion P R} (C : MonotoneSubdivision model edges)
    (d : Dart g) : Sees R (P.pt (source edges d)) (P.pt (destination edges d)) := by
  intro x hx
  rcases C.dart_cover d with hd | ⟨f,hf,hd⟩
  · have hS := C.outside.reversed d hd
    have hBack : x ∈ segment ℝ (P.pt (destination edges d)) (P.pt (source edges d)) := by
      rw [segment_symm]
      exact hx
    have hFront := model.sides.onFrontier _ hS hBack
    exact model.sides.closed.closure_eq ▸ frontier_subset_closure hFront
  · obtain ⟨i,hE⟩ := f.onBoundary d hd
    have hA : source edges d = f.labels i := congrArg Prod.fst hE
    have hB : destination edges d = f.labels (f.model.boundary.next i) := congrArg Prod.snd hE
    rw [hA,hB] at hx
    have hFront := f.model.sides.onFrontier _ (f.model.boundary.outgoing i) hx
    exact C.subset f hf (f.model.sides.closed.closure_eq ▸ frontier_subset_closure hFront)

theorem subdivision_edge_count_le_visible {model : LoopRegion P R} (C : MonotoneSubdivision model edges)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    g ≤ (visibleEdges P R).card := by
  classical
  have hSub : edges.toList.toFinset ⊆ visibleEdges P R := by
    intro e he
    have hMem := List.mem_toFinset.mp he
    obtain ⟨i,hi,hAt⟩ := List.mem_iff_getElem.mp hMem
    rw [Vector.getElem_toList] at hAt
    have hIdx : i < g := by simpa using hi
    let d : Dart g := ⟨i,by omega⟩
    have hE : endpoints edges d = e := by
      simpa only [endpoints,d,dite_eq_left hIdx] using hAt
    have hSee := subdivision_dart_visible C d
    change Sees R (P.pt (endpoints edges d).1) (P.pt (endpoints edges d).2) at hSee
    rw [hE] at hSee
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hRight _ hMem,hSee⟩
  have hCard := Finset.card_le_card hSub
  simpa only [List.toFinset_card_of_nodup hNo,Vector.length_toList] using hCard

private theorem double_edge_log_le {n g : ℕ} (hn : 0 < n) (hg : g ≤ n^2) :
    (2*g).log2+2 ≤ 2*(n.log2+2) := by
  by_cases hZero : 2*g = 0
  · simp [hZero]
  let a := 2^(n.log2+1)
  have hA : n < a := Nat.lt_log2_self
  have hPos : 0 < a := hn.trans hA
  have hSquare : n^2 < a*a := by
    rw [pow_two]
    exact (Nat.mul_lt_mul_of_pos_left hA hn).trans (Nat.mul_lt_mul_of_pos_right hA hPos)
  have hPow : 2*g < 2^(2*n.log2+3) := calc
    _ ≤ 2*n^2 := Nat.mul_le_mul_left _ hg
    _ < 2*(a*a) := Nat.mul_lt_mul_of_pos_left hSquare (by decide)
    _ = 2^1*(2^(n.log2+1)*2^(n.log2+1)) := by simp [a]
    _ = 2^(1+((n.log2+1)+(n.log2+1))) := by rw [← pow_add,← pow_add]
    _ = _ := by congr 1; omega
  have hLog := (Nat.log2_lt hZero).mpr hPow
  omega

private theorem subdivision_total_budget {n g m : ℕ} (hn : 3 ≤ n) (hGN : g ≤ m)
    (hm : n ≤ m) (hSquare : m ≤ n^2) :
    150*(n.log2+2)*(n+1)+subdivisionTriangulationBudget n g+18000*(m*(n.log2+2))+10 ≤
      19400*(m*(n.log2+2))+94 := by
  let L := n.log2+2
  let M := m*L
  have hL : 2 ≤ L := by simp [L]
  have hLog : (2*g).log2+2 ≤ 2*L := double_edge_log_le (by omega) (hGN.trans hSquare)
  have hRows : max 1 (2*g) ≤ 2*m := max_le (by omega) (by omega)
  have hOrbit : 128*((2*g).log2+2)*max 1 (2*g) ≤ 512*M := calc
    _ ≤ 128*(2*L)*(2*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hLog) hRows
    _ = 512*M := by dsimp [M]; ring
  have hShear : 150*L*(n+1) ≤ 200*M := calc
    _ = (150*(n+1))*L := by ring
    _ ≤ (200*m)*L := Nat.mul_le_mul_right L (by omega)
    _ = 200*M := by dsimp [M]; ring
  have hMass : 2*m ≤ M := by
    simpa only [Nat.mul_comm] using (Nat.mul_le_mul_left m hL)
  change 150*L*(n+1)+subdivisionTriangulationBudget n g+18000*M+10 ≤ 19400*M+94
  unfold subdivisionTriangulationBudget
  omega

theorem maximizeSparseSpatialAreaFromSubdivision_visible_rate [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (C : MonotoneSubdivision model.sheared edges) (hGP : Projection.GeneralPosition P)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, ((sheared P).pt e.1).1 < ((sheared P).pt e.2).1)
    (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSparseSpatialAreaFromSubdivision model hn C hGP hNo hRight size
    let m := (originalVisiblePairs P R).card
    ContainedBest P R size result.out ∧
      result.steps ≤ 19400*(m*(n.log2+2))+94 +
        (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let m := (originalVisiblePairs P R).card
  let report := reportSparseFromOriginalSubdivision model hn C hGP hNo hRight
  obtain ⟨hComplete,hLength,_⟩ := reportSparseFromOriginalSubdivision_verified model hn C hGP hNo hRight
  let fan := model.sheared.boundary.fanModel ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P)
    model.sheared.compact model.sheared.exterior model.sheared.left
  have hBoundary := model.sheared.boundary.report_edges fan report.out hComplete
  have hm : n ≤ m := by
    change report.out.edges.length = m at hLength
    rwa [hLength] at hBoundary
  have hg := subdivision_edge_count_le_visible C hNo hRight
  rw [visibleEdges_sheared_card] at hg
  have hSquare : m ≤ n^2 := by
    have hc := Finset.card_le_univ (originalVisiblePairs P R)
    simpa [m,Fintype.card_prod,pow_two] using hc
  have hPre := subdivision_total_budget hn hg hm hSquare
  obtain ⟨hBest,hCost⟩ := maximizeSparseSpatialAreaFromSubdivision_verified model hn C hGP hNo hRight size hSize
  refine ⟨hBest,hCost.trans ?_⟩
  exact Nat.add_le_add_right hPre _

end

end ConvexLean.PolygonVisibility.ParentJournal
