import ConvexLean.PolygonHalfEdgeInteriorRows
import ConvexLean.PolygonHalfEdgeLocalMonotone
import ConvexLean.PolygonLocalMonotonePartition

/-! Read the actual computed interior orbits of a certified monotone
subdivision and form compact boundary loops. -/

namespace ConvexLean.PolygonVisibility.HalfEdge

open Cost (Counted)
open ParentJournal FunnelTraversal
open scoped Topology
noncomputable section

variable {n m : ℕ} {P : Input n} {R : Set Point} {edges : Edges n m}

structure MonotoneSubdivision (model : LoopRegion P R) (edges : Edges n m) where
  faces : List (InteriorBoundary P edges)
  outside : ExteriorBoundary model.sides edges
  subset : ∀ f ∈ faces, f.region ⊆ R
  disjoint : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ g → Disjoint (interior f.region) (interior g.region)
  dart_cover : ∀ d : Dart m, d ∈ outside.darts ∨ ∃ f ∈ faces, d ∈ f.darts
  dart_disjoint : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ g → ∀ d ∈ f.darts, d ∉ g.darts
  region_cover : ∀ x ∈ R, ∃ f ∈ faces, x ∈ f.region
  exteriorDart : Dart m
  exterior_mem : exteriorDart ∈ outside.darts
  exterior_separate : ∀ f ∈ faces, exteriorDart ∉ f.darts
  monotone : ∀ f ∈ faces, 3 ≤ f.size ∧
    (∀ i, monotoneVertexKind (P.onEmbedding f.labels) f.model.boundary.next i ≠ .split) ∧
    (∀ i, monotoneVertexKind (P.onEmbedding f.labels) f.model.boundary.next i ≠ .merge)

private theorem subdiv_rows {model : LoopRegion P R} (C : MonotoneSubdivision model edges)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    let result := interiorFaceRows P edges C.exteriorDart
    result.out.Nodup ∧
      (∀ row ∈ result.out, row ∈ (extractFaceCycles P edges).out ∧ (row.map (source edges)).Nodup ∧
        ∃ f ∈ C.faces, CyclicRotation row f.darts) ∧
      (∀ f ∈ C.faces, ∃! row, row ∈ result.out ∧ CyclicRotation row f.darts) ∧
      result.out.flatten.length ≤ 2*m ∧ result.out.length ≤ 2*m ∧
      result.steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+264*m+24*n+56 :=
  interiorFaceRows_verified model hGP hX hNo hRight C.faces C.outside C.subset C.disjoint C.dart_cover
    C.exteriorDart C.exterior_mem C.exterior_separate

private theorem subdiv_row_shape {model : LoopRegion P R} (C : MonotoneSubdivision model edges)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (row : List (Dart m)) (hr : row ∈ (interiorFaceRows P edges C.exteriorDart).out) :
    ∃ nodup : (row.map (source edges)).Nodup, ∃ length : 3 ≤ (loopOfDartRow edges row nodup).size,
      ∃ f ∈ C.faces, CyclicRotation row f.darts ∧
        (LocalMonotoneLoop.mk (loopOfDartRow edges row nodup) length).Certified P f.region := by
  obtain ⟨hRaw,hSimple,f,hf,hRot⟩ := (subdiv_rows C hGP hX hNo hRight).2.1 row hr
  obtain ⟨hSize,hNoSplit,hNoMerge⟩ := C.monotone f hf
  obtain ⟨hLen,hCertified⟩ := extracted_row_local_monotone f hSize hRaw hRot hSimple hNoSplit hNoMerge
  exact ⟨hSimple,hLen,f,hf,hRot,hCertified⟩

private def attachedMonotoneLoop {rows : List (List (Dart m))}
    (hGood : ∀ row ∈ rows, ∃ hNo : (row.map (source edges)).Nodup, 3 ≤ (loopOfDartRow edges row hNo).size)
    (entry : {row // row ∈ rows}) : LocalMonotoneLoop n :=
  ⟨loopOfDartRow edges entry.val (hGood entry.val entry.property).choose,
    (hGood entry.val entry.property).choose_spec⟩

private theorem subdiv_row_sizes {model : LoopRegion P R} (C : MonotoneSubdivision model edges)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (row : List (Dart m)) (hr : row ∈ (interiorFaceRows P edges C.exteriorDart).out) :
    ∃ hNo : (row.map (source edges)).Nodup, 3 ≤ (loopOfDartRow edges row hNo).size := by
  obtain ⟨hNo,hlen,_⟩ := subdiv_row_shape C hGP hX hNo hRight row hr
  exact ⟨hNo,hlen⟩

def prepareSubdivisionLoops {model : LoopRegion P R} (C : MonotoneSubdivision model edges)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    Counted (List (LocalMonotoneLoop n)) :=
  let rows := interiorFaceRows P edges C.exteriorDart
  let loops := rows.out.attach.map (attachedMonotoneLoop (edges := edges) (subdiv_row_sizes C hGP hX hNo hRight))
  ⟨loops,rows.steps+16*rows.out.flatten.length+8*rows.out.length+8⟩

theorem prepareSubdivisionLoops_verified {model : LoopRegion P R} (C : MonotoneSubdivision model edges)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    let result := prepareSubdivisionLoops C hGP hX hNo hRight
    LocalMonotonePartition P result.out R ∧
      result.steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+312*m+24*n+64 := by
  classical
  let rows := interiorFaceRows P edges C.exteriorDart
  let mkLoop := attachedMonotoneLoop (edges := edges) (subdiv_row_sizes C hGP hX hNo hRight)
  obtain ⟨hRowsNo,_,hEvery,hMass,hRowsCount,hSteps⟩ := subdiv_rows C hGP hX hNo hRight
  have hChoice (row : {r // r ∈ rows.out}) :
      ∃ f ∈ C.faces, CyclicRotation row.val f.darts ∧ (mkLoop row).Certified P f.region := by
    obtain ⟨hn,hl,f,hf,hRot,hCert⟩ := subdiv_row_shape C hGP hX hNo hRight row.val row.property
    exact ⟨f,hf,hRot,hCert⟩
  let chosen (row : {r // r ∈ rows.out}) : InteriorBoundary P edges := (hChoice row).choose
  let cells := rows.out.attach.map fun row => (mkLoop row,(chosen row).region)
  have hChosen (row : {r // r ∈ rows.out}) := (hChoice row).choose_spec
  have hInjective : Function.Injective chosen := by
    intro a b he
    apply Subtype.ext
    obtain ⟨row,_,hUnique⟩ := hEvery (chosen a) (hChosen a).1
    have hA := hUnique a.val ⟨a.property,(hChosen a).2.1⟩
    have hB : b.val = row := hUnique b.val ⟨b.property,he.symm ▸ (hChosen b).2.1⟩
    exact hA.trans hB.symm
  have hAllFace (f : InteriorBoundary P edges) (hf : f ∈ C.faces) : ∃ row, chosen row = f := by
    obtain ⟨row,⟨hr,hRot⟩,_⟩ := hEvery f hf
    let entry : {r // r ∈ rows.out} := ⟨row,hr⟩
    refine ⟨entry,?_⟩
    by_contra hNe
    obtain ⟨d,_,hHead⟩ := List.exists_cons_of_ne_nil f.nonempty
    have hd : d ∈ f.darts := hHead.symm ▸ List.mem_cons_self
    have hIn : d ∈ (chosen entry).darts := ((hChosen entry).2.1.mem_iff d).mp ((hRot.mem_iff d).mpr hd)
    exact C.dart_disjoint _ (hChosen entry).1 f hf hNe d hIn hd
  have hCert (cell : LocalMonotoneLoop n × Set Point) (hc : cell ∈ cells) : cell.1.Certified P cell.2 := by
    obtain ⟨entry,_,rfl⟩ := List.mem_map.mp hc
    exact (hChosen entry).2.2
  have hPair : cells.Pairwise (fun a b => Disjoint (interior a.2) (interior b.2)) := by
    rw [List.pairwise_map]
    have hAttached : rows.out.attach.Nodup := List.Nodup.of_map Subtype.val (by simpa using hRowsNo)
    exact hAttached.imp (fun {a b} hNe =>
      C.disjoint _ (hChosen a).1 _ (hChosen b).1 (fun he => hNe (hInjective he)))
  have hCover : localPieceUnion cells = R := by
    ext x
    rw [mem_localPieceUnion]
    constructor
    · rintro ⟨cell,hc,hx⟩
      obtain ⟨entry,_,rfl⟩ := List.mem_map.mp hc
      exact C.subset _ (hChosen entry).1 hx
    · intro hx
      obtain ⟨f,hf,hIn⟩ := C.region_cover x hx
      obtain ⟨entry,hEntry⟩ := hAllFace f hf
      exact ⟨(mkLoop entry,(chosen entry).region),List.mem_map.mpr ⟨entry,by simp,rfl⟩,hEntry.symm ▸ hIn⟩
  have hPart := LocalMonotonePartition.of_closed_cell_cover cells hCert hPair hCover
  refine ⟨?_,?_⟩
  · simpa only [cells,List.map_map,Function.comp_def,prepareSubdivisionLoops,rows,mkLoop] using hPart
  · change rows.steps+16*rows.out.flatten.length+8*rows.out.length+8 ≤ _
    change rows.steps ≤ _ at hSteps
    change rows.out.flatten.length ≤ _ at hMass
    change rows.out.length ≤ _ at hRowsCount
    omega

def triangulateMonotoneSubdivision {model : LoopRegion P R} (C : MonotoneSubdivision model edges)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    Counted (Σ faces : ℕ, RawTriangles n faces) :=
  let loops := prepareSubdivisionLoops C hGP hX hNo hRight
  let mesh := prepareLocalMonotoneMesh P loops.out
  ⟨mesh.out,loops.steps+mesh.steps+4⟩

theorem triangulateMonotoneSubdivision_verified [NeZero n] {model : LoopRegion P R} (hn : 3 ≤ n)
    (C : MonotoneSubdivision model edges) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    let result := triangulateMonotoneSubdivision C hGP hX hNo hRight
    let raw := result.out.2
    result.out.1 = n-2 ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      (∀ i, raw.faceTurn P i < 0) ∧
      result.steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+312*m+922*n+84 := by
  let loops := prepareSubdivisionLoops C hGP hX hNo hRight
  let mesh := prepareLocalMonotoneMesh P loops.out
  obtain ⟨hPart,hLoopCost⟩ := prepareSubdivisionLoops_verified C hGP hX hNo hRight
  obtain ⟨hCount,hConform,hCover,hCW,hMeshCost⟩ := prepareLocalMonotoneMesh_verified model hn hPart hGP hX
  refine ⟨hCount,hConform,hCover,hCW,?_⟩
  change loops.steps+mesh.steps+4 ≤ _
  change loops.steps ≤ _ at hLoopCost
  change mesh.steps ≤ _ at hMeshCost
  omega

private theorem subdiv_row_sizes_at {model : LoopRegion P R} (d : Dart m)
    (hCertificate : ∃ C : MonotoneSubdivision model edges, C.exteriorDart = d)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (row : List (Dart m)) (hr : row ∈ (interiorFaceRows P edges d).out) :
    ∃ hNo : (row.map (source edges)).Nodup, 3 ≤ (loopOfDartRow edges row hNo).size := by
  obtain ⟨C,rfl⟩ := hCertificate
  exact subdiv_row_sizes C hGP hX hNo hRight row hr

/-- Read the computed interior orbits using the exterior dart alone. The
    subdivision certificate is used only to justify the size of each loop. -/
def prepareSubdivisionLoopsAt {model : LoopRegion P R} (d : Dart m)
    (hCertificate : ∃ C : MonotoneSubdivision model edges, C.exteriorDart = d)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    Counted (List (LocalMonotoneLoop n)) :=
  let rows := interiorFaceRows P edges d
  let loops := rows.out.attach.map
    (attachedMonotoneLoop (edges := edges) (subdiv_row_sizes_at d hCertificate hGP hX hNo hRight))
  ⟨loops,rows.steps+16*rows.out.flatten.length+8*rows.out.length+8⟩

theorem prepareSubdivisionLoopsAt_eq {model : LoopRegion P R} (d : Dart m)
    (hCertificate : ∃ C : MonotoneSubdivision model edges, C.exteriorDart = d)
    (C : MonotoneSubdivision model edges) (hMarker : C.exteriorDart = d)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    prepareSubdivisionLoopsAt d hCertificate hGP hX hNo hRight = prepareSubdivisionLoops C hGP hX hNo hRight := by
  subst d
  rfl

theorem prepareSubdivisionLoopsAt_verified {model : LoopRegion P R} (d : Dart m)
    (hCertificate : ∃ C : MonotoneSubdivision model edges, C.exteriorDart = d)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    let result := prepareSubdivisionLoopsAt d hCertificate hGP hX hNo hRight
    LocalMonotonePartition P result.out R ∧
      result.steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+312*m+24*n+64 := by
  have hExists := hCertificate
  obtain ⟨C,hMarker⟩ := hExists
  simpa only [prepareSubdivisionLoopsAt_eq d hCertificate C hMarker hGP hX hNo hRight] using
    prepareSubdivisionLoops_verified C hGP hX hNo hRight

/-- Triangulate the computed monotone pieces selected by an exterior dart. -/
def triangulateMonotoneSubdivisionAt {model : LoopRegion P R} (d : Dart m)
    (hCertificate : ∃ C : MonotoneSubdivision model edges, C.exteriorDart = d)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    Counted (Σ faces : ℕ, RawTriangles n faces) :=
  let loops := prepareSubdivisionLoopsAt d hCertificate hGP hX hNo hRight
  let mesh := prepareLocalMonotoneMesh P loops.out
  ⟨mesh.out,loops.steps+mesh.steps+4⟩

theorem triangulateMonotoneSubdivisionAt_eq {model : LoopRegion P R} (d : Dart m)
    (hCertificate : ∃ C : MonotoneSubdivision model edges, C.exteriorDart = d)
    (C : MonotoneSubdivision model edges) (hMarker : C.exteriorDart = d)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    triangulateMonotoneSubdivisionAt d hCertificate hGP hX hNo hRight =
      triangulateMonotoneSubdivision C hGP hX hNo hRight := by
  subst d
  rfl

theorem triangulateMonotoneSubdivisionAt_verified [NeZero n] {model : LoopRegion P R} (hn : 3 ≤ n)
    (d : Dart m) (hCertificate : ∃ C : MonotoneSubdivision model edges, C.exteriorDart = d)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    let result := triangulateMonotoneSubdivisionAt d hCertificate hGP hX hNo hRight
    let raw := result.out.2
    result.out.1 = n-2 ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      (∀ i, raw.faceTurn P i < 0) ∧
      result.steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+312*m+922*n+84 := by
  intro result
  have hExists := hCertificate
  obtain ⟨C,hMarker⟩ := hExists
  have hSame : result = triangulateMonotoneSubdivision C hGP hX hNo hRight :=
    triangulateMonotoneSubdivisionAt_eq d hCertificate C hMarker hGP hX hNo hRight
  rw [hSame]
  exact triangulateMonotoneSubdivision_verified hn C hGP hX hNo hRight

end

end ConvexLean.PolygonVisibility.HalfEdge
