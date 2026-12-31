import ConvexLean.PolygonCanonicalBoundary
import ConvexLean.PolygonMonotoneActualHalfEdgeGraph
import ConvexLean.PolygonMonotoneSweepCompletion
import ConvexLean.PolygonSubdivisionCertified
import ConvexLean.PolygonSubdivisionMonotoneGraph
import ConvexLean.PolygonAutomaticSparseArea

/-! The executed helper sweep supplies the physical half-edge graph and its
monotone subdivision certificate. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open HalfEdge MonotoneStatus PolygonSubdivision
open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private def certifySweptGraph [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) :
    Counted (CertifiedSubdivision model) := by
  let canonical := model.withLabelCycle (by omega)
  let B := canonical.boundary
  let swept := prepareMonotoneDiagonals P B.next
  let cuts := swept.out
  let assembled := assembleMonotoneEdges B cuts
  let edges := assembled.out
  let marker := assembledExteriorDart B cuts 0
  have hNext : B.next = model.boundary.next := (model.next_eq_polygonLabelCycle (by omega)).symm
  obtain ⟨hNo,hRight,_,hEdges,hMarker,_⟩ := assembleSweptHalfEdgeGraph_verified B 0 canonical.left canonical.compact hGP hX
  obtain ⟨hStrict,hPair⟩ := prepareMonotoneDiagonals_geometry B canonical.left canonical.compact hGP hX
  have hCuts := preparedMonotoneCuts B canonical.left canonical.compact hGP hX
  have hIn (c : Fin n × Fin n) (hc : c ∈ cuts) : openEdge P c ⊆ interior R := (hStrict c hc).2
  have hCertificate : ∃ faces, PolygonSubdivision.Certificate model.sides cuts faces :=
    certify_noncrossing_subdivision model hn hGP hX cuts
      (fun c hc => ⟨fun h => (hStrict c hc).1.ne (congrArg (fun i => (P.pt i).1) h).symm,hIn c hc⟩) hPair
  have hDart (e : Fin n × Fin n) (he : ∃ c ∈ cuts, e = c ∨ e = c.swap) : ∃ d, endpoints edges d = e :=
    (assembleMonotoneEdges_unique_dart B cuts hGP hX hCuts e (Or.inr (Or.inr he))).exists
  obtain ⟨hSplit,hMerge⟩ := prepareMonotoneDiagonals_completes_split_merge_geometry B canonical.left canonical.compact hGP hX
  have hSplitDart (v : Fin n) (hv : monotoneVertexKind P model.boundary.next v = .split) :
      ∃ d, source edges d = v ∧ (P.pt (destination edges d)).1 < (P.pt v).1 := by
    obtain ⟨u,hu,hLeft⟩ := hSplit v (hNext.symm ▸ hv)
    obtain ⟨d,hd⟩ := hDart (v,u) ⟨(v,u),hu,Or.inl rfl⟩
    have hd' : destination edges d = u := congrArg Prod.snd hd
    exact ⟨d,congrArg Prod.fst hd,hd'.symm ▸ hLeft⟩
  have hMergeDart (v : Fin n) (hv : monotoneVertexKind P model.boundary.next v = .merge) :
      ∃ d, source edges d = v ∧ (P.pt v).1 < (P.pt (destination edges d)).1 := by
    obtain ⟨u,hu,hRightward⟩ := hMerge v (hNext.symm ▸ hv)
    obtain ⟨d,hd⟩ := hDart (v,u) ⟨(u,v),hu,Or.inr rfl⟩
    have hd' : destination edges d = u := congrArg Prod.snd hd
    exact ⟨d,congrArg Prod.fst hd,hd'.symm ▸ hRightward⟩
  have hCertified : ∃ C : MonotoneSubdivision model edges, C.exteriorDart = marker := by
    let C := MonotoneSubdivision.ofGeometric model hn hGP hX hCertificate.choose_spec hIn edges hEdges
      (endpoints_injective P edges hNo hRight) marker hMarker hSplitDart hMergeDart
    exact ⟨C,rfl⟩
  exact ⟨⟨n+cuts.length,edges,marker,hCertified,hNo,hRight⟩,(swept.steps+assembled.steps+16)+4*cuts.length+4⟩

def sweptSubdivisionSetup [NeZero n] : CertifiedSubdivisionSetup n := fun model hn hGP hX =>
  certifySweptGraph model hn hGP hX

def sweptSubdivisionBudget (n : ℕ) : ℕ := 2404*(n*(n.log2+2))

theorem sweptSubdivisionSetup_bounded [NeZero n] :
    CertifiedSubdivisionSetup.bounded (sweptSubdivisionSetup (n := n)) (sweptSubdivisionBudget n) := by
  intro Q T model hn hGP hX
  let canonical := model.withLabelCycle (by omega)
  let cuts := (prepareMonotoneDiagonals Q canonical.boundary.next).out
  let graph := assembleSweptHalfEdgeGraph canonical.boundary 0
  have hCost := (assembleSweptHalfEdgeGraph_verified canonical.boundary 0 canonical.left canonical.compact hGP hX).2.2.2.2.2
  have hScale : 1800*((n+1)*(n.log2+2)) ≤ 2400*(n*(n.log2+2)) := calc
    _ = (1800*(n+1))*(n.log2+2) := by ring
    _ ≤ (2400*n)*(n.log2+2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hLog : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by norm_num; omega)
  have hMass : 3*n ≤ n*(n.log2+2) := by
    simpa only [Nat.mul_comm] using (Nat.mul_le_mul_left n (show 3 ≤ n.log2+2 by omega))
  have hCuts : cuts.length ≤ 2*n := prepareMonotoneDiagonals_card_le Q canonical.boundary.next hX
  change graph.steps+4*cuts.length+4 ≤ sweptSubdivisionBudget n
  change graph.steps ≤ _ at hCost
  unfold sweptSubdivisionBudget
  omega

theorem sweptSubdivisionSetup_edgeCount [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) :
    (sweptSubdivisionSetup model hn hGP hX).out.edgeCount ≤ 3*n := by
  let canonical := model.withLabelCycle (by omega)
  let cuts := (prepareMonotoneDiagonals P canonical.boundary.next).out
  have hLen : cuts.length ≤ 2*n := prepareMonotoneDiagonals_card_le P canonical.boundary.next hX
  change n+cuts.length ≤ 3*n
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal
