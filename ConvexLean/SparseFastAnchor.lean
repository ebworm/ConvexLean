import ConvexLean.SparseArenaIndex
import ConvexLean.EmptyDagCount

/-! Transport the sparse path language and its unambiguity through the
    compact topological index. -/
namespace ConvexLean.PathRepresentation.ArcList

variable {m N : ℕ} {P : Input m} {p : Fin m} {V : Type*} [DecidableEq V]
variable {D : LabeledDAG V (Fin N)} {L : ArcList D}

private theorem BoundedOrder.anchorRead (B : BoundedOrder L) (hSource : D.label D.source = none)
    (verts : Fin N ≃ Projection.RightVertex P p) (path : List (Fin B.nodes.size)) :
    (B.code D.source :: path).filterMap (fun i => (D.label (B.value i)).map verts) =
      (path.filterMap (D.label ∘ B.value)).map verts := by
  simp only [List.filterMap_cons,B.value_code B.source_mem,hSource,Option.map_none,List.map_filterMap,
    Function.comp_apply]

def BoundedOrder.anchor (B : BoundedOrder L) (hSource : D.label D.source = none)
    (verts : Fin N ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin N), D.Spells word ↔
      2 ≤ word.length ∧ Projection.TerrainClique (word.map verts)) : EmptyDagSolve.AnchorDAG P p := by
  refine ⟨B.nodes.size,B.indexed,B.code D.source,B.code D.sink,fun i => (D.label (B.value i)).map verts,?_⟩
  intro word
  constructor
  · rintro ⟨path,hPath,hRead⟩
    let labels := path.filterMap (D.label ∘ B.value)
    have hLang := ((B.spells_iff labels).trans (hLanguage labels)).mp ⟨path,hPath,rfl⟩
    have he : labels.map verts = word := (B.anchorRead hSource verts path).symm.trans hRead
    rw [← he,List.length_map]
    exact hLang
  · rintro ⟨hLength,hClique⟩
    let labels := word.map verts.symm
    have he : labels.map verts = word := by simp [labels,List.map_map,Function.comp_def]
    have hLen : 2 ≤ labels.length := by simpa [labels] using hLength
    obtain ⟨path,hPath,hRead⟩ := ((B.spells_iff labels).trans (hLanguage labels)).mpr
      ⟨hLen,he.symm ▸ hClique⟩
    exact ⟨path,hPath,(B.anchorRead hSource verts path).trans ((congrArg (List.map verts) hRead).trans he)⟩

theorem BoundedOrder.anchor_unambiguous (B : BoundedOrder L) (hSource : D.label D.source = none)
    (verts : Fin N ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin N), D.Spells word ↔
      2 ≤ word.length ∧ Projection.TerrainClique (word.map verts))
    (hU : ∀ {xs ys}, Walk D.arc D.source D.sink xs → Walk D.arc D.source D.sink ys →
      D.read xs = D.read ys → xs = ys) : (B.anchor hSource verts hLanguage).Unambiguous := by
  intro xs ys hx hy he
  change List (Fin B.nodes.size) at xs ys
  change Walk B.indexed.Arc (B.code D.source) (B.code D.sink) xs at hx
  change Walk B.indexed.Arc (B.code D.source) (B.code D.sink) ys at hy
  change (B.code D.source :: xs).filterMap (fun i => (D.label (B.value i)).map verts) =
    (B.code D.source :: ys).filterMap (fun i => (D.label (B.value i)).map verts) at he
  rw [B.anchorRead hSource verts xs,B.anchorRead hSource verts ys] at he
  have hWords := (List.map_injective_iff.mpr verts.injective) he
  have hX := B.walk_decode hx
  have hY := B.walk_decode hy
  rw [B.value_code B.source_mem,B.value_code B.sink_mem] at hX hY
  have hRead : D.read (xs.map B.value) = D.read (ys.map B.value) := by
    change (xs.map B.value).filterMap D.label = (ys.map B.value).filterMap D.label
    rw [List.filterMap_map,List.filterMap_map]
    exact hWords
  have hInj : Function.Injective B.value := by
    intro a b hab
    simpa only [B.code_value] using congrArg B.code hab
  exact (List.map_injective_iff.mpr hInj) (hU hX hY hRead)

theorem BoundedOrder.anchor_emit_endpoints (B : BoundedOrder L) (hSource : D.label D.source = none)
    (hTarget : D.label D.sink = none) (verts : Fin N ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin N), D.Spells word ↔
      2 ≤ word.length ∧ Projection.TerrainClique (word.map verts)) :
    let a := B.anchor hSource verts hLanguage
    a.emit a.source = none ∧ a.emit a.target = none := by
  change (D.label (B.value (B.code D.source))).map verts = none ∧
    (D.label (B.value (B.code D.sink))).map verts = none
  rw [B.value_code B.source_mem,B.value_code B.sink_mem,hSource,hTarget]
  exact ⟨rfl,rfl⟩

end ConvexLean.PathRepresentation.ArcList

namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts PathRepresentation

private theorem polygon_language {m n H : ℕ} {P : Input m} {p : Fin m} {G : OrderedGraph (Fin n)}
    (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    (q : SparseLiveAssembly.Prepared H) (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out)
    (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), G.Clique word ↔ Projection.TerrainClique (word.map verts))
    (word : List (Fin n)) :
    let layout := SparseLiveAssembly.layout F hPad hX hG fallback test hTest
    (indexedGraph hG fallback test q hq false layout).Spells word ↔
      2 ≤ word.length ∧ Projection.TerrainClique (word.map verts) := by
  intro layout
  rw [indexedGraph_spells hG fallback test q hq false layout hX word]
  simp [Accepts,hLanguage word,and_comm]

def compactAnchor {m n H : ℕ} {P : Input m} {p : Fin m} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    (q : SparseLiveAssembly.Prepared H) (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out)
    (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), G.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    EmptyDagSolve.AnchorDAG P p :=
  let layout := SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  let B := (indexedPhase hG fallback test q hq false layout).order
  B.anchor rfl verts (polygon_language F hPad hX hG fallback test hTest q hq verts hLanguage)

theorem compactAnchor_unambiguous {m n H : ℕ} {P : Input m} {p : Fin m} {G : OrderedGraph (Fin n)}
    (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    (q : SparseLiveAssembly.Prepared H) (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out)
    (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), G.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    (compactAnchor F hPad hX hG fallback test hTest q hq verts hLanguage).Unambiguous :=
  let layout := SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  let B := (indexedPhase hG fallback test q hq false layout).order
  B.anchor_unambiguous rfl verts (polygon_language F hPad hX hG fallback test hTest q hq verts hLanguage)
    (indexedGraph_unambiguous hG fallback test q hq false layout hX)

theorem compactAnchor_emit_endpoints {m n H : ℕ} {P : Input m} {p : Fin m} {G : OrderedGraph (Fin n)}
    (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    (q : SparseLiveAssembly.Prepared H) (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out)
    (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), G.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    let a := compactAnchor F hPad hX hG fallback test hTest q hq verts hLanguage
    a.emit a.source = none ∧ a.emit a.target = none :=
  let layout := SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  let B := (indexedPhase hG fallback test q hq false layout).order
  B.anchor_emit_endpoints rfl rfl verts
    (polygon_language F hPad hX hG fallback test hTest q hq verts hLanguage)

end ConvexLean.CutSchedule.SparseCutRuns
