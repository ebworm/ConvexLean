import ConvexLean.SparseFamilyLanguage
import ConvexLean.SparseGraphIndex
import ConvexLean.EmptyDagSolve

/-! The certified emitted language can run through the same indexed
    longest-path interface as the dense reference. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open OrderedGraph DyadicCuts OfflineTimeTree PathRepresentation

def familyEdges {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (short : Bool) (ports : Lists H) (entry : ℕ → Port H → Option ℕ) : List (Edge H) :=
  (assemble n short (prepare n F.arrays).out.1 ports entry).out

theorem family_rank {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) {hPad : n ≤ 2^H}
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (short : Bool) {ports : Lists H} {entry : ℕ → Port H → Option ℕ}
    (layout : Layout F hPad ports entry)
    {a b : Node H} (h : (a,b) ∈ familyEdges F short ports entry) :
    rank n (familyEdges F short ports entry) a < rank n (familyEdges F short ports entry) b := by
  apply rank_advances h
  simp only [familyEdges,assemble,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range] at h
  rcases h with (h | ⟨⟨u,v⟩,he,hEq⟩) | ⟨vertex,hv,h⟩
  · cases short with
    | false => simp at h
    | true =>
      have he : (a,b) = (.source,.sink) := by simpa using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inl (by simp [phase])
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hEq
    have hAux := (global_arcs F.arrays).mp he
    have hReplay := runCut_replay (F.arrays v.cut) (hG v.cut)
    exact Or.inr ⟨by simp only [phase,hAux.1],hReplay.forward hAux.2⟩
  · exact vertex_advances short (entry vertex) hv
      (fun _ hp => output_before_cut F.arrays F.side_eq hG hv ((layout.outputs ⟨vertex,hv⟩).subset hp))
      (fun _ hp => input_after_cut F.arrays hv ((layout.inputs ⟨vertex,hv⟩).subset hp)) h

def boundedLabel {H : ℕ} (n : ℕ) (node : Node H) : Option (Fin n) :=
  node.label.bind fun v => if h : v < n then some ⟨v,h⟩ else none

theorem boundedLabel_map {H n : ℕ} {u : Node H}
    (h : ∀ v, u.label = some v → v < n) : (boundedLabel n u).map Fin.val = u.label := by
  cases he : u.label with
  | none => simp [boundedLabel,he]
  | some v => simp [boundedLabel,he,h v he]

theorem Step.typed_read {H n : ℕ} {short : Bool} {runs : List (Result H)} {ports : Lists H}
    {entry : ℕ → Port H → Option ℕ} {u v : Node H} {xs : List (Node H)}
    (h : Walk (Step n short runs ports entry) u v xs) :
    (xs.filterMap (boundedLabel n)).map Fin.val = xs.filterMap Node.label := by
  induction h with
  | nil => rfl
  | @cons x y z tail hArc _ ih =>
    have hLabel : (boundedLabel n y).map Fin.val = y.label := by
      cases hArc with
      | init hv => simp [boundedLabel,Node.label,hv]
      | emit hv _ => simp [boundedLabel,Node.label,hv]
      | _ => rfl
    cases he : boundedLabel n y with
    | none =>
      simp only [he,Option.map_none] at hLabel
      simp only [List.filterMap_cons,he,← hLabel,ih]
    | some k =>
      simp only [he,Option.map_some] at hLabel
      simp only [List.filterMap_cons,he,← hLabel,List.map_cons,ih]

def familyDAG {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) {hPad : n ≤ 2^H}
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (short : Bool) {ports : Lists H} {entry : ℕ → Port H → Option ℕ}
    (layout : Layout F hPad ports entry) : LabeledDAG (Node H) (Fin n) :=
  let es := familyEdges F short ports entry
  ⟨fun a b => (a,b) ∈ es,rank n es,family_rank F hG short layout,boundedLabel n,.source,.sink,
    (by intro he; cases he),rfl,rfl⟩

def familyArcs {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) {hPad : n ≤ 2^H}
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (short : Bool) {ports : Lists H} {entry : ℕ → Port H → Option ℕ}
    (layout : Layout F hPad ports entry) : ArcList (familyDAG F hG short layout) :=
  ⟨familyEdges F short ports entry,Iff.rfl⟩

theorem familyDAG_language {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (hPad : n ≤ 2^H)
    (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (short : Bool) {ports : Lists H} {entry : ℕ → Port H → Option ℕ} (layout : Layout F hPad ports entry)
    (word : List (Fin n)) :
    (familyDAG F hG short layout).Spells word ↔ Accepts G short word := by
  have hStep {a b} : (familyDAG F hG short layout).arc a b ↔ (forFamily F short ports entry).Arc a b :=
    arc_iff_step _ _ _ _
  have hConvert {a b : Node H} {path : List (Node H)} :
      Walk (familyDAG F hG short layout).arc a b path ↔
        Walk (forFamily F short ports entry).Arc a b path := by
    constructor
    · intro h
      induction h with
      | nil => exact .nil _
      | cons ha _ ih => exact .cons (hStep.mp ha) ih
    · intro h
      induction h with
      | nil => exact .nil _
      | cons ha _ ih => exact .cons (hStep.mpr ha) ih
  constructor
  · rintro ⟨path,hPath,hRead⟩
    have h := hConvert.mp hPath
    have hWords := Step.typed_read h
    change (path.filterMap (boundedLabel n)).map Fin.val = path.filterMap Node.label at hWords
    change path.filterMap (boundedLabel n) = word at hRead
    exact (family_language F hPad hX hG short layout word).mp ⟨path,h,hWords.symm.trans (congrArg (List.map Fin.val) hRead)⟩
  · intro hWord
    obtain ⟨path,hPath,hRead⟩ := (family_language F hPad hX hG short layout word).mpr hWord
    have he : (path.filterMap (boundedLabel n)).map Fin.val = word.map Fin.val :=
      (Step.typed_read hPath).trans hRead
    exact ⟨path,hConvert.mpr hPath,List.map_injective_iff.mpr Fin.val_injective he⟩

theorem familyDAG_indexed_language {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (hPad : n ≤ 2^H)
    (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (short : Bool) {ports : Lists H} {entry : ℕ → Port H → Option ℕ} (layout : Layout F hPad ports entry)
    (word : List (Fin n)) :
    let L := familyArcs F hG short layout
    (∃ path, Walk L.indexed.Arc (L.code Node.source) (L.code Node.sink) path ∧
      path.filterMap (boundedLabel n ∘ L.decode) = word) ↔ Accepts G short word :=
  ((familyArcs F hG short layout).spells_iff word).trans (familyDAG_language F hPad hX hG short layout word)

def anchorDAG {m n H : ℕ} {P : Input m} {p : Fin m} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    {ports : Lists H} {entry : ℕ → Port H → Option ℕ} (layout : Layout F hPad ports entry)
    (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), G.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    EmptyDagSolve.AnchorDAG P p := by
  let L := familyArcs F hG false layout
  let label := fun j : Fin L.order.length => boundedLabel n (L.decode j)
  let source := L.code Node.source
  let sink := L.code Node.sink
  have hSource : label source = none := by
    have hDec : L.decode source = (Node.source : Node H) := L.decode_code L.source_mem
    change boundedLabel n (L.decode source) = none
    rw [hDec]
    rfl
  have hRead (path : List (Fin L.order.length)) :
      (source :: path).filterMap (fun i => (label i).map verts) = (path.filterMap label).map verts := by
    simp only [List.filterMap_cons,hSource,Option.map_none,List.map_filterMap]
  refine ⟨L.order.length,L.indexed,source,sink,fun i => (label i).map verts,?_⟩
  intro word
  constructor
  · rintro ⟨path,hPath,hW⟩
    let localWord := path.filterMap label
    have hLang := (familyDAG_indexed_language F hPad hX hG false layout localWord).mp ⟨path,hPath,rfl⟩
    obtain ⟨hClique,hLength⟩ := hLang
    have he : localWord.map verts = word := (hRead path).symm.trans hW
    rw [← he,List.length_map]
    exact ⟨by simpa using hLength,(hLanguage localWord).mp hClique⟩
  · rintro ⟨hLength,hClique⟩
    let localWord := word.map verts.symm
    have he : localWord.map verts = word := by simp [localWord,List.map_map,Function.comp_def]
    have hGWord : G.Clique localWord := (hLanguage localWord).mpr (he.symm ▸ hClique)
    have hL : 2 ≤ localWord.length := by simpa [localWord] using hLength
    obtain ⟨path,hPath,hW⟩ := (familyDAG_indexed_language F hPad hX hG false layout localWord).mpr
      ⟨hGWord,Or.inr hL⟩
    refine ⟨path,hPath,?_⟩
    rw [hRead,show path.filterMap label = localWord from hW,he]

end ConvexLean.CutSchedule.SparseCutRuns
