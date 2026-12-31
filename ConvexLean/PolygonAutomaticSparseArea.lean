import ConvexLean.PolygonSubdivisionAreaRate

/-! The counted subdivision producer starts from the actual fast-shear
coordinates, which are also used by visibility and area optimization. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open HalfEdge FanPrepare FunnelTraversal
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure CertifiedSubdivision (model : LoopRegion P R) where
  edgeCount : ℕ
  edges : Edges n edgeCount
  exteriorDart : Dart edgeCount
  certificate : ∃ C : MonotoneSubdivision model edges, C.exteriorDart = exteriorDart
  nodup : edges.toList.Nodup
  forward : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1

abbrev CertifiedSubdivisionSetup (n : ℕ) :=
  ∀ {Q : Input n} {T : Set Point}, (model : LoopRegion Q T) → 3 ≤ n →
    Projection.GeneralPosition Q → (Function.Injective fun i => (Q.pt i).1) → Counted (CertifiedSubdivision model)

def CertifiedSubdivisionSetup.bounded (setup : CertifiedSubdivisionSetup n) (budget : ℕ) : Prop :=
  ∀ {Q : Input n} {T : Set Point} (model : LoopRegion Q T) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition Q) (hX : Function.Injective fun i => (Q.pt i).1),
    (setup model hn hGP hX).steps ≤ budget

private def reportSparseFromCertifiedSubdivision [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (graph : CertifiedSubdivision model) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) : Counted (Reports P R) := by
  let mesh := triangulateMonotoneSubdivisionAt graph.exteriorDart graph.certificate hGP hX graph.nodup graph.forward
  obtain ⟨_,hMesh,hCover,hCW,_⟩ := triangulateMonotoneSubdivisionAt_verified hn graph.exteriorDart graph.certificate
    hGP hX graph.nodup graph.forward
  let report := reportSparseFromPolygonMesh model hn mesh.out.2 hGP hX hCW hMesh hCover
  exact ⟨report.out,mesh.steps+report.steps+4⟩

private theorem reportSparseFromCertifiedSubdivision_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (graph : CertifiedSubdivision model) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) :
    let result := reportSparseFromCertifiedSubdivision model hn graph hGP hX
    let m := (visibleEdges P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧
      result.steps ≤ subdivisionTriangulationBudget n graph.edgeCount+18000*(m*(n.log2+2))+4 := by
  let mesh := triangulateMonotoneSubdivisionAt graph.exteriorDart graph.certificate hGP hX graph.nodup graph.forward
  obtain ⟨hCount,hMesh,hCover,hCW,hWork⟩ := triangulateMonotoneSubdivisionAt_verified hn graph.exteriorDart
    graph.certificate hGP hX graph.nodup graph.forward
  have hFaces : mesh.out.1 ≤ n := hCount.symm ▸ Nat.sub_le _ _
  let report := reportSparseFromPolygonMesh model hn mesh.out.2 hGP hX hCW hMesh hCover
  obtain ⟨hComplete,hLength,hReport⟩ := reportSparseFromPolygonMesh_verified model hn mesh.out.2 hGP hX hCW hMesh hCover hFaces
  refine ⟨hComplete,hLength,?_⟩
  change mesh.steps+report.steps+4 ≤ _
  change mesh.steps ≤ subdivisionTriangulationBudget n graph.edgeCount at hWork
  change report.steps ≤ _ at hReport
  omega

private def reportSparseWithSetup [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) : Counted (Reports P R) :=
  let run := setup model hn hGP hX
  let graph := run.out
  let report := reportSparseFromCertifiedSubdivision model hn graph hGP hX
  ⟨report.out,run.steps+report.steps+4⟩

private theorem graph_log_bound {n g : ℕ} (hn : 0 < n) (hg : g ≤ n^2) :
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

private theorem reportSparseWithSetup_verified [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) :
    let result := reportSparseWithSetup setup model hn hGP hX
    let m := (visibleEdges P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧ n ≤ m ∧
      result.steps ≤ (setup model hn hGP hX).steps+19200*(m*(n.log2+2))+92 := by
  let run := setup model hn hGP hX
  let graph := run.out
  let report := reportSparseFromCertifiedSubdivision model hn graph hGP hX
  let m := (visibleEdges P R).card
  let L := n.log2+2
  let M := m*L
  obtain ⟨hComplete,hLen,hSteps⟩ := reportSparseFromCertifiedSubdivision_verified model hn graph hGP hX
  have hBoundary := model.boundary.report_edges (model.boundary.fanModel hGP hX model.compact model.exterior model.left)
    report.out hComplete
  have hm : n ≤ m := by
    change report.out.edges.length = m at hLen
    rwa [hLen] at hBoundary
  have hg : graph.edgeCount ≤ m := by
    obtain ⟨C,_⟩ := graph.certificate
    exact subdivision_edge_count_le_visible C graph.nodup graph.forward
  have hSquare : m ≤ n^2 := by
    have h := Finset.card_le_univ (visibleEdges P R)
    simpa [m,Fintype.card_prod,pow_two] using h
  have hLog : (2*graph.edgeCount).log2+2 ≤ 2*L := graph_log_bound (by omega) (hg.trans hSquare)
  have hRows : max 1 (2*graph.edgeCount) ≤ 2*m := max_le (by omega) (by omega)
  have hOrbit : 128*((2*graph.edgeCount).log2+2)*max 1 (2*graph.edgeCount) ≤ 512*M := calc
    _ ≤ 128*(2*L)*(2*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hLog) hRows
    _ = 512*M := by dsimp [M]; ring
  have hMass : 2*m ≤ M := by
    rw [Nat.mul_comm 2 m]
    exact Nat.mul_le_mul_left m (show 2 ≤ L by simp [L])
  have hRate : report.steps ≤ 19200*M+88 := by
    change report.steps ≤ subdivisionTriangulationBudget n graph.edgeCount+18000*M+4 at hSteps
    unfold subdivisionTriangulationBudget at hSteps
    omega
  refine ⟨hComplete,hLen,hm,?_⟩
  change run.steps+report.steps+4 ≤ run.steps+19200*M+92
  omega

structure PreparedAutomaticReport (P : Input n) (R : Set Point) where
  coordinates : Input n
  exactCoordinates : coordinates = sheared P
  reported : Counted (Reports coordinates (shear (shearCoefficient P) '' R))
  complete : reported.out.Complete

def preparedAutomaticReport [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) : PreparedAutomaticReport P R := by
  let coordinates := CoordinateFastShear.run P
  let hQ : coordinates.out = sheared P := CoordinateFastShear.run_out P
  let modelQ : LoopRegion coordinates.out (shear (shearCoefficient P) '' R) := hQ.symm ▸ model.sheared
  have hGPQ : Projection.GeneralPosition coordinates.out := hQ.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  have hXQ : Function.Injective fun i => (coordinates.out.pt i).1 := hQ.symm ▸ sheared_x_injective P
  let report := reportSparseWithSetup setup modelQ hn hGPQ hXQ
  have hComplete : report.out.Complete := (reportSparseWithSetup_verified setup modelQ hn hGPQ hXQ).1
  exact ⟨coordinates.out,hQ,⟨report.out,coordinates.steps+report.steps+4⟩,hComplete⟩

theorem preparedAutomaticReport_verified [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (budget : ℕ) (hBudget : setup.bounded budget) (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let result := preparedAutomaticReport setup model hn hGP
    let m := (originalVisiblePairs P R).card
    result.reported.out.edges.length = m ∧ n ≤ m ∧
      result.reported.steps ≤ budget+19400*(m*(n.log2+2))+96 := by
  let coordinates := CoordinateFastShear.run P
  let hQ : coordinates.out = sheared P := CoordinateFastShear.run_out P
  let modelQ : LoopRegion coordinates.out (shear (shearCoefficient P) '' R) := hQ.symm ▸ model.sheared
  have hGPQ : Projection.GeneralPosition coordinates.out := hQ.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  have hXQ : Function.Injective fun i => (coordinates.out.pt i).1 := hQ.symm ▸ sheared_x_injective P
  let report := reportSparseWithSetup setup modelQ hn hGPQ hXQ
  let m := (originalVisiblePairs P R).card
  let L := n.log2+2
  let M := m*L
  have hCard : (visibleEdges coordinates.out (shear (shearCoefficient P) '' R)).card = m := by
    rw [hQ,visibleEdges_sheared_card]
  obtain ⟨_,hLen,hm,hWork⟩ := reportSparseWithSetup_verified setup modelQ hn hGPQ hXQ
  rw [hCard] at hLen hm hWork
  have hSetup := hBudget modelQ hn hGPQ hXQ
  have hShear : coordinates.steps ≤ 200*M := calc
    _ ≤ 150*L*(n+1) := CoordinateFastShear.run_steps P
    _ = (150*(n+1))*L := by ring
    _ ≤ (200*m)*L := Nat.mul_le_mul_right L (by omega)
    _ = 200*M := by dsimp [M]; ring
  refine ⟨hLen,hm,?_⟩
  change coordinates.steps+report.steps+4 ≤ budget+19400*M+96
  change report.steps ≤ (setup modelQ hn hGPQ hXQ).steps+19200*M+92 at hWork
  omega

def reportSparseRawFromSetup [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) :
    Counted (Reports (sheared P) (shear (shearCoefficient P) '' R)) :=
  let run := preparedAutomaticReport setup model hn hGP
  ⟨run.exactCoordinates ▸ run.reported.out,run.reported.steps⟩

private theorem castReport_edges {Q Q' : Input n} {T : Set Point} (h : Q = Q') (report : Reports Q T) :
    (show Reports Q' T from h ▸ report).edges = report.edges := by
  subst Q'
  rfl

private theorem castReport_complete {Q Q' : Input n} {T : Set Point} (h : Q = Q') (report : Reports Q T)
    (hComplete : report.Complete) : (show Reports Q' T from h ▸ report).Complete := by
  subst Q'
  exact hComplete

theorem reportSparseRawFromSetup_verified [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (budget : ℕ) (hBudget : setup.bounded budget) (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let result := reportSparseRawFromSetup setup model hn hGP
    let m := (originalVisiblePairs P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧ n ≤ m ∧
      result.steps ≤ budget+19400*(m*(n.log2+2))+96 := by
  let run := preparedAutomaticReport setup model hn hGP
  obtain ⟨hLength,hm,hWork⟩ := preparedAutomaticReport_verified setup budget hBudget model hn hGP
  refine ⟨castReport_complete run.exactCoordinates run.reported.out run.complete,?_,hm,hWork⟩
  change (show Reports (sheared P) (shear (shearCoefficient P) '' R) from run.exactCoordinates ▸ run.reported.out).edges.length = _
  rw [castReport_edges]
  exact hLength

def maximizeSparseRawSpatialAreaFromSetup [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) (size : Option ℕ) :
    Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let run := preparedAutomaticReport setup model hn hGP
  let modelQ : LoopRegion run.coordinates (shear (shearCoefficient P) '' R) := run.exactCoordinates.symm ▸ model.sheared
  let hGPQ : Projection.GeneralPosition run.coordinates := run.exactCoordinates.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let hXQ : Function.Injective fun i => (run.coordinates.pt i).1 := run.exactCoordinates.symm ▸ sheared_x_injective P
  maximizeSpatialAreaFromReport (P := run.coordinates)
    (modelQ.boundary.fanModel hGPQ hXQ modelQ.compact modelQ.exterior modelQ.left) run.reported run.complete size

theorem maximizeSparseRawSpatialAreaFromSetup_verified [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (budget : ℕ) (hBudget : setup.bounded budget) (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSparseRawSpatialAreaFromSetup setup model hn hGP size
    let m := (originalVisiblePairs P R).card
    ContainedBest P R size result.out ∧
      result.steps ≤ budget+19400*(m*(n.log2+2))+98 +
        (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let run := preparedAutomaticReport setup model hn hGP
  let modelQ : LoopRegion run.coordinates (shear (shearCoefficient P) '' R) := run.exactCoordinates.symm ▸ model.sheared
  let hGPQ : Projection.GeneralPosition run.coordinates := run.exactCoordinates.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let hXQ : Function.Injective fun i => (run.coordinates.pt i).1 := run.exactCoordinates.symm ▸ sheared_x_injective P
  let F := modelQ.boundary.fanModel hGPQ hXQ modelQ.compact modelQ.exterior modelQ.left
  let charged := maximizeSpatialAreaFromReport F run.reported run.complete size
  let m := (originalVisiblePairs P R).card
  let overhead := budget+19400*(m*(n.log2+2))
  let work := (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4))
  obtain ⟨hBest,hCost⟩ := maximizeSpatialAreaFromReport_verified modelQ.boundary F modelQ.compact run.reported
    run.complete size hSize
  have hBest' : ContainedBest (sheared P) (shear (shearCoefficient P) '' R) size charged.out :=
    run.exactCoordinates ▸ hBest
  refine ⟨(containedBest_sheared_iff size _).mp hBest',?_⟩
  obtain ⟨_,_,hReport⟩ := preparedAutomaticReport_verified setup budget hBudget model hn hGP
  have hBound : run.reported.steps ≤ overhead+96 := hReport
  have hCard : (visibleEdges run.coordinates (shear (shearCoefficient P) '' R)).card = m := by
    rw [run.exactCoordinates,visibleEdges_sheared_card]
  change charged.steps ≤ run.reported.steps+_+2 at hCost
  rw [hCard] at hCost
  change charged.steps ≤ overhead+98+work
  calc
    charged.steps ≤ run.reported.steps+work+2 := hCost
    _ ≤ overhead+96+work+2 := Nat.add_le_add_right (Nat.add_le_add_right hBound _) _
    _ = overhead+98+work := by rw [Nat.add_right_comm (overhead+96) work 2,Nat.add_assoc]

theorem reportSparseRawFromSetup_linearithmic_rate [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (factor : ℕ) (hBudget : setup.bounded (factor*(n*(n.log2+2)))) (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let result := reportSparseRawFromSetup setup model hn hGP
    let m := (originalVisiblePairs P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧
      result.steps ≤ (factor+19400)*(m*(n.log2+2))+96 := by
  let result := reportSparseRawFromSetup setup model hn hGP
  let m := (originalVisiblePairs P R).card
  let L := n.log2+2
  obtain ⟨hComplete,hLength,hm,hWork⟩ := reportSparseRawFromSetup_verified setup _ hBudget model hn hGP
  have hSetup : factor*(n*L) ≤ factor*(m*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
  have hRate : (factor+19400)*(m*L) = factor*(m*L)+19400*(m*L) := Nat.add_mul _ _ _
  refine ⟨hComplete,hLength,?_⟩
  change result.steps ≤ (factor+19400)*(m*L)+96
  change result.steps ≤ factor*(n*L)+19400*(m*L)+96 at hWork
  rw [hRate]
  exact hWork.trans (Nat.add_le_add_right (Nat.add_le_add_right hSetup _) 96)

theorem maximizeSparseRawSpatialAreaFromSetup_linearithmic_rate [NeZero n] (setup : CertifiedSubdivisionSetup n)
    (factor : ℕ) (hBudget : setup.bounded (factor*(n*(n.log2+2)))) (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSparseRawSpatialAreaFromSetup setup model hn hGP size
    let m := (originalVisiblePairs P R).card
    ContainedBest P R size result.out ∧
      result.steps ≤ (factor+19400)*(m*(n.log2+2))+98 +
        (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let result := maximizeSparseRawSpatialAreaFromSetup setup model hn hGP size
  let m := (originalVisiblePairs P R).card
  let L := n.log2+2
  let work := (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4))
  obtain ⟨_,_,hm,_⟩ := reportSparseRawFromSetup_verified setup _ hBudget model hn hGP
  obtain ⟨hBest,hWork⟩ := maximizeSparseRawSpatialAreaFromSetup_verified setup _ hBudget model hn hGP size hSize
  have hSetup : factor*(n*L) ≤ factor*(m*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
  have hRate : (factor+19400)*(m*L) = factor*(m*L)+19400*(m*L) := Nat.add_mul _ _ _
  refine ⟨hBest,?_⟩
  change result.steps ≤ (factor+19400)*(m*L)+98+work
  change result.steps ≤ factor*(n*L)+19400*(m*L)+98+work at hWork
  rw [hRate]
  exact hWork.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hSetup _) 98) work)

end

end ConvexLean.PolygonVisibility.ParentJournal
