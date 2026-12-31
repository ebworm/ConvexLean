import ConvexLean.SparseArenaOrder
import ConvexLean.SparseCutAdjacency

/-! A counting bucket pass builds a topological enumeration for the
    actual sparse vertex arena and its physical arcs. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts OfflineTimeTree PathRepresentation

variable {n H : ℕ} {G : OrderedGraph (Fin n)} {F : CutFamily G H} {hPad : n ≤ 2^H}
variable (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
variable (fallback : Fin n) (test : Fin n → Fin n → Bool)

theorem physical_advances
    (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    {short : Bool} {a b : Node H}
    (h : (a,b) ∈ familyEdges F short (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry) :
    Advances n a b := by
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
  · exact vertex_advances short ((SparseLiveAssembly.prepare F hG fallback test).out.entry vertex) hv
      (fun _ hp => output_before_cut F.arrays F.side_eq hG hv ((layout.outputs ⟨vertex,hv⟩).subset hp))
      (fun _ hp => input_after_cut F.arrays hv ((layout.inputs ⟨vertex,hv⟩).subset hp)) h

def phaseCapacity (H : ℕ) : ℕ := 2*2^H+3

def phaseWord {H : ℕ} (n : ℕ) : Node H → ℕ
  | .auxiliary p => 2*((p.cut.2.val <<< (p.cut.1.val+1))+(1 <<< p.cut.1.val))
  | a => phase n a

theorem phaseWord_eq {H n : ℕ} (a : Node H) : phaseWord n a = phase n a := by
  cases a <;> simp [phaseWord,phase,SparseCutAdjacency.base_shift,SparseCutAdjacency.side_shift]

theorem phase_bound {q : SparseLiveAssembly.Prepared H} {a : Node H}
    (ha : Present n q a) (hPad : n ≤ 2^H) : phase n a < phaseCapacity H := by
  cases ha with
  | source => simp [phase,phaseCapacity]
  | sink => simp only [phase,phaseCapacity]; omega
  | initial hv => simp only [phase,phaseCapacity]; omega
  | arrived hv _ => simp only [phase,phaseCapacity]; omega
  | choice hv _ => simp only [phase,phaseCapacity]; omega
  | @auxiliary r id _ _ =>
    have h := midpoint_lt r.cut
    change 2*midpoint r.cut < 2*2^H+3
    omega

def indexedGraph (q : SparseLiveAssembly.Prepared H)
    (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out) (short : Bool)
    (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry) :
    LabeledDAG (Node H) (Fin n) := by
  let es := (assemble n short q.runs q.ports q.entry).out
  refine ⟨fun a b => (a,b) ∈ es,arenaRank n q,?_,boundedLabel n,.source,.sink,
    (by intro he; cases he),rfl,rfl⟩
  intro a b h
  change (a,b) ∈ (assemble n short q.runs q.ports q.entry).out at h
  subst q
  exact arena_rank_lt
    (subrank_bound hG fallback test layout (step_endpoints hG fallback test layout ((arc_iff_step _ _ _ _).mp h)).1)
    (physical_advances hG fallback test layout h)

def indexedArcs (q : SparseLiveAssembly.Prepared H)
    (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out) (short : Bool)
    (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry) :
    ArcList (indexedGraph hG fallback test q hq short layout) :=
  ⟨(assemble n short q.runs q.ports q.entry).out,Iff.rfl⟩

def indexedPhase (q : SparseLiveAssembly.Prepared H)
    (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out) (short : Bool)
    (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry) :
    ArcList.PhaseOrder (indexedArcs hG fallback test q hq short layout) := by
  let cols := choiceColumns n q.ports
  have hOrder : (arenaNodes n q).Nodup ∧ (arenaNodes n q).Pairwise
      (fun a b => phase n a = phase n b → arenaRank n q a ≤ arenaRank n q b) :=
    hq.symm ▸ arena_orderedWithin hG fallback test layout
  refine ⟨arenaNodes n q,phaseWord n,phaseCapacity H,rawCode n q cols,rawCapacity n q,
    ?_,?_,?_,hOrder.1,?_,?_,?_,?_,?_⟩
  · exact fun _ ha => (phaseWord_eq _).symm ▸ phase_bound (present_iff_mem.mpr ha) hPad
  · subst q
    exact fun _ ha => rawBound hG fallback test layout (present_iff_mem.mpr ha)
  · subst q
    exact fun _ ha _ hb he => rawCode_inj hG fallback test layout
      (present_iff_mem.mpr ha) (present_iff_mem.mpr hb) he
  · change (arenaNodes n q).Pairwise (fun a b => phaseWord n a = phaseWord n b →
      arenaRank n q a ≤ arenaRank n q b)
    simpa only [phaseWord_eq] using hOrder.2
  · subst q
    intro u hu v _ he
    simp only [phaseWord_eq] at he
    exact (arena_rank_lt (subrank_bound hG fallback test layout (present_iff_mem.mpr hu)) (Or.inl he)).le
  · subst q
    intro a b hb
    obtain ⟨ha,hb⟩ := step_endpoints hG fallback test layout ((arc_iff_step _ _ _ _).mp hb)
    exact ⟨present_iff_mem.mp ha,present_iff_mem.mp hb⟩
  · exact present_iff_mem.mp .source
  · exact present_iff_mem.mp .sink

set_option maxHeartbeats 800000 in
theorem indexedGraph_spells (q : SparseLiveAssembly.Prepared H)
    (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out) (short : Bool)
    (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    (hX : G.Capped) (word : List (Fin n)) :
    (indexedGraph hG fallback test q hq short layout).Spells word ↔ Accepts G short word := by
  subst q
  let q := (SparseLiveAssembly.prepare F hG fallback test).out
  change (∃ path : List (Node H),
    Walk (fun a b => (a,b) ∈ familyEdges F short q.ports q.entry) .source .sink path ∧
      path.filterMap (boundedLabel n) = word) ↔ Accepts G short word
  exact familyDAG_language F hPad hX hG short layout word

theorem indexedGraph_language (q : SparseLiveAssembly.Prepared H)
    (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out) (short : Bool)
    (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    (hX : G.Capped) (word : List (Fin n)) :
    let B := (indexedPhase hG fallback test q hq short layout).order
    (∃ path, Walk B.indexed.Arc (B.code Node.source) (B.code Node.sink) path ∧
      path.filterMap (boundedLabel n ∘ B.value) = word) ↔ Accepts G short word := by
  let B := (indexedPhase hG fallback test q hq short layout).order
  change (∃ path, Walk B.indexed.Arc (B.code (indexedGraph hG fallback test q hq short layout).source)
    (B.code (indexedGraph hG fallback test q hq short layout).sink) path ∧
      path.filterMap ((indexedGraph hG fallback test q hq short layout).label ∘ B.value) = word) ↔ _
  exact (B.spells_iff word).trans (indexedGraph_spells hG fallback test q hq short layout hX word)

theorem indexedGraph_unambiguous (q : SparseLiveAssembly.Prepared H)
    (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out) (short : Bool)
    (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    (hX : G.Capped) :
    let D := indexedGraph hG fallback test q hq short layout
    ∀ {xs ys}, Walk D.arc D.source D.sink xs → Walk D.arc D.source D.sink ys → D.read xs = D.read ys → xs = ys := by
  subst q
  let q := (SparseLiveAssembly.prepare F hG fallback test).out
  let es := familyEdges F short q.ports q.entry
  have hStep {a b : Node H} : (a,b) ∈ es → (forFamily F short q.ports q.entry).Arc a b :=
    (arc_iff_step short q.runs q.ports q.entry).mp
  have hWalk {a b : Node H} {path : List (Node H)} (h : Walk (fun u v => (u,v) ∈ es) a b path) :
      Walk (forFamily F short q.ports q.entry).Arc a b path := by
    induction h with
    | nil => exact .nil _
    | cons he _ ih => exact .cons (hStep he) ih
  change ∀ {xs ys : List (Node H)}, Walk (fun a b => (a,b) ∈ es) .source .sink xs →
    Walk (fun a b => (a,b) ∈ es) .source .sink ys →
    xs.filterMap (boundedLabel n) = ys.filterMap (boundedLabel n) → xs = ys
  intro xs ys hx hy hRead
  apply family_unambiguous F hPad hX hG short layout (hWalk hx) (hWalk hy)
  change xs.filterMap Node.label = ys.filterMap Node.label
  rw [← Step.typed_read (hWalk hx),← Step.typed_read (hWalk hy)]
  exact congrArg (List.map Fin.val) hRead

end ConvexLean.CutSchedule.SparseCutRuns
