import ConvexLean.SparseLiveAssembly
import ConvexLean.SparseFamilyIndex

/-! The actual live-port pruning and cached entries discharge the sparse
    language certificate required by the empty polygon reducer. -/
namespace ConvexLean.CutSchedule.SparseLiveAssembly

open OrderedGraph DyadicCuts OfflineTimeTree PathRepresentation
open scoped List

theorem layout {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (hPad : n ≤ 2^H)
    (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b) :
    let q := (prepare F hG fallback test).out
    SparseCutRuns.Layout F hPad q.ports q.entry := by
  intro q
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    change (prune n (SparseCutRuns.prepare n F.arrays).out.2
      (SparseLivePorts.makeAll F.arrays hG).out).out.leftPorts.getD v.val [] <+ _
    rw [prune_out]
    exact List.filter_sublist
  · intro v
    change (prune n (SparseCutRuns.prepare n F.arrays).out.2
      (SparseLivePorts.makeAll F.arrays hG).out).out.rightPorts.getD v.val [] <+ _
    rw [prune_in]
    exact List.filter_sublist
  · intro u v h
    obtain ⟨p,hP,a,hA,hPaths⟩ := edge_ports F hPad hG fallback test h
    exact ⟨p,hP,a,hA,hPaths.exists⟩
  · intro u v w a b k hu hv ha hb hCodeA hCodeB
    obtain ⟨j,hJ,hRoute⟩ := compatible_entry F hPad hX hG fallback test hTest hu hv ha hb hCodeA hCodeB
    change q.entry v.val a.port = some j at hJ
    have hIndex := (List.getElem?_eq_some_iff.mp hb).choose
    constructor
    · rintro ⟨i,hI,hEntry⟩
      have he := Option.some.inj (hJ.symm.trans hEntry)
      exact hRoute.mp (CliquePrefix.SuffixList.unique_exit (he.symm ▸ hI) hIndex)
    · intro he
      obtain ⟨path,hPath,_⟩ := hRoute.mpr he
      exact ⟨j,(CliquePrefix.SuffixList.route_iff.mp hPath).1,hJ⟩

def anchorDAG {m n H : ℕ} {P : Input m} {p : Fin m} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), G.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    EmptyDagSolve.AnchorDAG P p :=
  SparseCutRuns.anchorDAG F hPad hX hG (layout F hPad hX hG fallback test hTest) verts hLanguage

end ConvexLean.CutSchedule.SparseLiveAssembly
