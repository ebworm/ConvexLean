import ConvexLean.SparsePathBlocks

/-! Reduce the emitted sparse graph to transitions between consecutive
    terrain vertices. Correct connections and suffix entries give exactly
    one path per accepted clique. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open OrderedGraph PathRepresentation

structure Link {H : ℕ} (C : Assembly H) (u v : Fin C.vertices) where
  outIndex : ℕ
  outPort : AtVertex H
  inPort : AtVertex H
  route : List (Port H)
  outAt : (C.ports.outputs u.val)[outIndex]? = some outPort
  inAt : inPort ∈ C.ports.inputs v.val
  connected : Walk C.CutArc outPort.port inPort.port route

inductive AtLabel {H : ℕ} (C : Assembly H) (v : Fin C.vertices)
  | initial
  | arrived (u : Fin C.vertices) (incoming : Link C u v)

def AtLabel.node {H : ℕ} {C : Assembly H} {v : Fin C.vertices} : AtLabel C v → Node H
  | .initial => .initial v.val
  | .arrived _ p => .arrived v.val p.inPort.port

def AtLabel.stop {H : ℕ} {C : Assembly H} {v : Fin C.vertices} : AtLabel C v → Prop
  | .initial => C.short = true
  | .arrived .. => True

def AtLabel.entryAt {H : ℕ} {C : Assembly H} {v : Fin C.vertices} : AtLabel C v → ℕ → Prop
  | .initial, j => j = 0
  | .arrived _ p, j => C.entry v.val p.inPort.port = some j

def AtLabel.previous {H : ℕ} {C : Assembly H} {v : Fin C.vertices} : AtLabel C v → Option (Fin C.vertices)
  | .initial => none
  | .arrived u _ => some u

theorem AtLabel.entry_unique {H : ℕ} {C : Assembly H} {v : Fin C.vertices} (p : AtLabel C v)
    {j k : ℕ} (h : p.entryAt j) (h' : p.entryAt k) : j = k := by
  cases p with
  | initial => exact h.trans h'.symm
  | arrived => exact Option.some.inj (h.symm.trans h')

structure ConnectionLanguage {H : ℕ} (C : Assembly H) (G : OrderedGraph (Fin C.vertices)) : Prop where
  sound : ∀ {u v}, Link C u v → G.edge u v
  complete : ∀ {u v}, G.edge u v → Nonempty (Link C u v)
  unique : ∀ {u v} (a b : Link C u v), a = b
  entry : ∀ {u v w} (a : Link C u v) (b : Link C v w),
    (∃ j ≤ b.outIndex, C.entry v.val a.inPort.port = some j) ↔ G.edge u w

def Assembly.read {H : ℕ} (_ : Assembly H) (xs : List (Node H)) : List ℕ := xs.filterMap Node.label

def Link.expand {H : ℕ} {C : Assembly H} {v w : Fin C.vertices} (p : Link C v w)
    (start : ℕ) (rest : List (Node H)) : List (Node H) :=
  .choice v.val start :: ((List.range' (start+1) (p.outIndex-start)).map (Node.choice v.val) ++
    (.auxiliary p.outPort.port :: (p.route.map Node.auxiliary ++ (.arrived w.val p.inPort.port :: rest))))

theorem Link.read_expand {H : ℕ} {C : Assembly H} {v w : Fin C.vertices} (p : Link C v w)
    (start : ℕ) (rest : List (Node H)) :
    C.read (p.expand start rest) = w.val :: C.read rest := by
  have h₁ : ((List.range' (start+1) (p.outIndex-start)).map (Node.choice (H := H) v.val)).filterMap Node.label = [] := by
    rw [List.filterMap_map]
    simp [Function.comp_def,Node.label]
  have h₂ : (p.route.map Node.auxiliary).filterMap Node.label = [] := by
    rw [List.filterMap_map]
    simp [Function.comp_def,Node.label]
  simp only [Link.expand,Assembly.read,List.filterMap_cons,List.filterMap_append,Node.label,List.nil_append,h₁,h₂]

theorem Link.walk_expand {H : ℕ} {C : Assembly H} {v w : Fin C.vertices} (p : Link C v w)
    (a : AtLabel C v) {start : ℕ} (hStart : a.entryAt start) (hJ : start ≤ p.outIndex)
    {rest : List (Node H)} (hTail : Walk C.Arc (.arrived w.val p.inPort.port) .sink rest) :
    Walk C.Arc a.node .sink (p.expand start rest) := by
  have hC := C.choice_exit v.isLt hJ p.outAt
  have hAux := C.lift_cut p.connected
  have hEmit : Walk C.Arc (.auxiliary p.inPort.port) .sink (.arrived w.val p.inPort.port :: rest) :=
    .cons (.emit w.isLt p.inAt) hTail
  have hEnd := (hC.append hAux).append hEmit
  have hCount := (List.getElem?_eq_some_iff.mp p.outAt).choose
  have hStartArc : C.Arc a.node (.choice v.val start) := by
    cases a with
    | initial =>
      have hs : start = 0 := hStart
      subst start
      exact .startChoice v.isLt (by omega)
    | arrived u previous =>
      exact .useEntry v.isLt previous.inAt hStart (hJ.trans_lt hCount)
  simpa only [Link.expand,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hEnd.cons hStartArc

theorem AtLabel.view {H : ℕ} {C : Assembly H} {v : Fin C.vertices} (a : AtLabel C v)
    {xs : List (Node H)} (h : Walk C.Arc a.node .sink xs) :
    (a.stop ∧ xs = [.sink]) ∨
      ∃ (w : Fin C.vertices) (p : Link C v w) (start : ℕ) (rest : List (Node H)),
        a.entryAt start ∧ start ≤ p.outIndex ∧ xs = p.expand start rest ∧
        Walk C.Arc (.arrived w.val p.inPort.port) .sink rest := by
  cases a with
  | initial =>
    rcases C.initial_block h with ⟨hShort,hEq⟩ | ⟨tail,hEq,hBlock⟩
    · exact Or.inl ⟨hShort,hEq⟩
    · obtain ⟨k,w,p,q,between,rest,hK,hP,hw,hq,hWalk,hTail,hRest⟩ := hBlock.split
      let link : Link C v ⟨w,hw⟩ := ⟨k,p,q,between,hP,hq,hWalk⟩
      exact Or.inr ⟨⟨w,hw⟩,link,0,rest,rfl,hK,by simp only [hEq,hTail,Link.expand,link],hRest⟩
  | arrived u previous =>
    rcases C.arrived_block h with hEq | ⟨start,tail,hEq,hEntry,hBlock⟩
    · exact Or.inl ⟨trivial,hEq⟩
    · obtain ⟨k,w,p,q,between,rest,hK,hP,hw,hq,hWalk,hTail,hRest⟩ := hBlock.split
      let link : Link C v ⟨w,hw⟩ := ⟨k,p,q,between,hP,hq,hWalk⟩
      exact Or.inr ⟨⟨w,hw⟩,link,start,rest,hEntry,hK,by simp only [hEq,hTail,Link.expand,link],hRest⟩

theorem AtLabel.view_nil {H : ℕ} {C : Assembly H} {v : Fin C.vertices} (a : AtLabel C v)
    {xs : List (Node H)} (h : Walk C.Arc a.node .sink xs) (hRead : C.read xs = []) :
    a.stop ∧ xs = [.sink] := by
  rcases a.view h with hStop | ⟨w,p,j,rest,_,_,rfl,_⟩
  · exact hStop
  · rw [p.read_expand] at hRead
    contradiction

theorem AtLabel.view_cons {H : ℕ} {C : Assembly H} {v w : Fin C.vertices} (a : AtLabel C v)
    {word : List (Fin C.vertices)} {xs : List (Node H)}
    (h : Walk C.Arc a.node .sink xs) (hRead : C.read xs = (w :: word).map Fin.val) :
    ∃ (p : Link C v w) (start : ℕ) (rest : List (Node H)),
      a.entryAt start ∧ start ≤ p.outIndex ∧ xs = p.expand start rest ∧
      Walk C.Arc (.arrived w.val p.inPort.port) .sink rest ∧ C.read rest = word.map Fin.val := by
  rcases a.view h with ⟨_,rfl⟩ | ⟨y,p,j,rest,hE,hJ,rfl,hTail⟩
  · change [] = w.val :: word.map Fin.val at hRead
    contradiction
  · rw [p.read_expand,List.map_cons] at hRead
    have he := Fin.ext (List.cons.inj hRead).1
    subst y
    exact ⟨p,j,rest,hE,hJ,rfl,hTail,(List.cons.inj hRead).2⟩

def LegalTail {n : ℕ} (G : OrderedGraph (Fin n)) :
    Option (Fin n) → Fin n → Prop → List (Fin n) → Prop
  | _, _, stop, [] => stop
  | previous, v, _, w :: rest =>
    G.edge v w ∧ (∀ u, previous = some u → G.edge u w) ∧ LegalTail G (some v) w True rest

theorem AtLabel.tail_sound {H : ℕ} {C : Assembly H} {G : OrderedGraph (Fin C.vertices)}
    (model : ConnectionLanguage C G) {word : List (Fin C.vertices)} {v : Fin C.vertices}
    (a : AtLabel C v) {xs : List (Node H)} (h : Walk C.Arc a.node .sink xs)
    (hRead : C.read xs = word.map Fin.val) : LegalTail G a.previous v a.stop word := by
  induction word generalizing v xs with
  | nil => exact (a.view_nil h hRead).1
  | cons w word ih =>
    obtain ⟨p,j,rest,hE,hJ,hEq,hTail,hRest⟩ := a.view_cons h hRead
    refine ⟨model.sound p,?_,?_⟩
    · intro u hu
      cases a with
      | initial => contradiction
      | arrived x prev =>
        change some x = some u at hu
        obtain rfl := Option.some.inj hu
        exact (model.entry prev p).mp ⟨j,hJ,hE⟩
    · exact ih (AtLabel.arrived v p) hTail hRest

theorem AtLabel.tail_complete {H : ℕ} {C : Assembly H} {G : OrderedGraph (Fin C.vertices)}
    (model : ConnectionLanguage C G) {word : List (Fin C.vertices)} {v : Fin C.vertices}
    (a : AtLabel C v) (h : LegalTail G a.previous v a.stop word) :
    ∃ xs, Walk C.Arc a.node .sink xs ∧ C.read xs = word.map Fin.val := by
  induction word generalizing v with
  | nil =>
    refine ⟨[.sink],?_,rfl⟩
    cases a with
    | initial => exact .cons (.stopInit v.isLt h) (.nil _)
    | arrived u p => exact .cons (.stopArrived v.isLt p.inAt) (.nil _)
  | cons w word ih =>
    obtain ⟨hEdge,hCross,hTail⟩ := h
    obtain ⟨p⟩ := model.complete hEdge
    obtain ⟨rest,hRest,hRead⟩ := ih (AtLabel.arrived v p) hTail
    have hStart : ∃ j ≤ p.outIndex, a.entryAt j := by
      cases a with
      | initial => exact ⟨0,Nat.zero_le _,rfl⟩
      | arrived u prev => exact (model.entry prev p).mpr (hCross u rfl)
    obtain ⟨j,hJ,hE⟩ := hStart
    exact ⟨_,p.walk_expand a hE hJ hRest,by rw [p.read_expand,hRead]; rfl⟩

theorem AtLabel.tail_unique {H : ℕ} {C : Assembly H} {G : OrderedGraph (Fin C.vertices)}
    (model : ConnectionLanguage C G) {word : List (Fin C.vertices)} {v : Fin C.vertices}
    (a : AtLabel C v) {xs ys : List (Node H)}
    (hx : Walk C.Arc a.node .sink xs) (hy : Walk C.Arc a.node .sink ys)
    (hX : C.read xs = word.map Fin.val) (hY : C.read ys = word.map Fin.val) : xs = ys := by
  induction word generalizing v xs ys with
  | nil => exact (a.view_nil hx hX).2.trans (a.view_nil hy hY).2.symm
  | cons w word ih =>
    obtain ⟨p,j,rest,hE,hJ,rfl,hTail,hRest⟩ := a.view_cons hx hX
    obtain ⟨q,k,rest',hE',hK,rfl,hTail',hRest'⟩ := a.view_cons hy hY
    have hP := model.unique p q
    subst q
    have hI := a.entry_unique hE hE'
    subst k
    rw [ih (AtLabel.arrived v p) hTail hTail' hRest hRest']

private theorem local_first_edge {n : ℕ} {G : OrderedGraph (Fin n)} {v w : Fin n} {xs : List (Fin n)}
    (h : G.LocalClique (v :: w :: xs)) : G.edge v w := by
  cases xs with
  | nil => exact h
  | cons z zs => exact h.1

private theorem arrived_legal {n : ℕ} {G : OrderedGraph (Fin n)} {u v : Fin n} {word : List (Fin n)}
    (hE : G.edge u v) : LegalTail G (some u) v True word ↔ G.LocalClique (u :: v :: word) := by
  induction word generalizing u v with
  | nil => simp [LegalTail,OrderedGraph.LocalClique,hE]
  | cons w word ih =>
    constructor
    · rintro ⟨hV,hU,hTail⟩
      exact ⟨hE,hU u rfl,(ih hV).mp hTail⟩
    · rintro ⟨_,hU,hTail⟩
      have hV := local_first_edge hTail
      exact ⟨hV,(fun z hz => (Option.some.inj hz) ▸ hU),(ih hV).mpr hTail⟩

private theorem initial_legal {n : ℕ} {G : OrderedGraph (Fin n)} {v : Fin n} {word : List (Fin n)}
    (short : Bool) : LegalTail G none v (short = true) word ↔
    G.LocalClique (v :: word) ∧ (short = true ∨ 2 ≤ (v :: word).length) := by
  cases word with
  | nil => simp [LegalTail,OrderedGraph.LocalClique]
  | cons w word =>
    constructor
    · rintro ⟨hE,_,hTail⟩
      exact ⟨(arrived_legal hE).mp hTail,Or.inr (by simp)⟩
    · rintro ⟨hL,_⟩
      have hE := local_first_edge hL
      exact ⟨hE,(by simp),(arrived_legal hE).mpr hL⟩

def Accepts {n : ℕ} (G : OrderedGraph (Fin n)) (short : Bool) (word : List (Fin n)) : Prop :=
  G.Clique word ∧ (short = true ∨ 2 ≤ word.length)

theorem Assembly.language {H : ℕ} {C : Assembly H} {G : OrderedGraph (Fin C.vertices)}
    (hX : G.Capped) (model : ConnectionLanguage C G) (word : List (Fin C.vertices)) :
    (∃ path, Walk C.Arc .source .sink path ∧ C.read path = word.map Fin.val) ↔ Accepts G C.short word := by
  constructor
  · rintro ⟨path,hPath,hRead⟩
    rcases C.source_block hPath with ⟨hShort,rfl⟩ | ⟨v,tail,hv,rfl,hTail⟩
    · have hNil : word = [] := by
        change [] = word.map Fin.val at hRead
        cases word with
        | nil => rfl
        | cons w ws => contradiction
      subst word
      simp [Accepts,hShort,OrderedGraph.Clique]
    · cases word with
      | nil => simp [Assembly.read,Node.label] at hRead
      | cons w ws =>
        have he : v = w.val := by
          have he' : v :: C.read tail = w.val :: ws.map Fin.val := by simpa [Assembly.read,Node.label] using hRead
          exact (List.cons.inj he').1
        have hRest : C.read tail = ws.map Fin.val := by
          simpa [Assembly.read,Node.label,he] using hRead
        have hTail' : Walk C.Arc (Node.initial w.val) .sink tail := by simpa [he] using hTail
        have hLegal := (AtLabel.initial (C := C) (v := w)).tail_sound model hTail' hRest
        obtain ⟨hLocal,hShort⟩ := (initial_legal C.short).mp hLegal
        exact ⟨(G.localClique_iff_clique hX _).mp hLocal,hShort⟩
  · rintro ⟨hClique,hShort⟩
    cases word with
    | nil =>
      have hs : C.short = true := by simpa using hShort
      exact ⟨[.sink],.cons (.empty hs) (.nil _),rfl⟩
    | cons v rest =>
      have hLegal := (initial_legal C.short).mpr ⟨(G.localClique_iff_clique hX _).mpr hClique,hShort⟩
      obtain ⟨xs,hWalk,hRead⟩ := (AtLabel.initial (C := C) (v := v)).tail_complete model hLegal
      refine ⟨.initial v.val :: xs,.cons (.init v.isLt) hWalk,?_⟩
      change v.val :: C.read xs = v.val :: rest.map Fin.val
      rw [hRead]

theorem Assembly.word_unique {H : ℕ} {C : Assembly H} {G : OrderedGraph (Fin C.vertices)}
    (model : ConnectionLanguage C G) {word : List (Fin C.vertices)} {xs ys : List (Node H)}
    (hx : Walk C.Arc .source .sink xs) (hy : Walk C.Arc .source .sink ys)
    (hX : C.read xs = word.map Fin.val) (hY : C.read ys = word.map Fin.val) : xs = ys := by
  rcases C.source_block hx with ⟨_,rfl⟩ | ⟨v,tail,hv,rfl,hTail⟩ <;>
    rcases C.source_block hy with ⟨_,rfl⟩ | ⟨w,rest,hw,rfl,hRest⟩
  · rfl
  · rw [← hX] at hY
    change w :: C.read rest = [] at hY
    contradiction
  · rw [← hY] at hX
    change v :: C.read tail = [] at hX
    contradiction
  · cases word with
    | nil => simp [Assembly.read,Node.label] at hX
    | cons z word =>
      have hX' : v :: C.read tail = z.val :: word.map Fin.val := by simpa [Assembly.read,Node.label] using hX
      have hY' : w :: C.read rest = z.val :: word.map Fin.val := by simpa [Assembly.read,Node.label] using hY
      obtain ⟨rfl,hX''⟩ := List.cons.inj hX'
      obtain ⟨rfl,hY''⟩ := List.cons.inj hY'
      exact congrArg (.initial z.val :: ·) ((AtLabel.initial (C := C) (v := z)).tail_unique model hTail hRest hX'' hY'')

private theorem step_label_bound {H : ℕ} {C : Assembly H} {a b : Node H} (h : C.Arc a b)
    {v : ℕ} (hLabel : b.label = some v) : v < C.vertices := by
  cases h with
  | init hv => simpa [Node.label] using (Option.some.inj hLabel ▸ hv)
  | emit hv hp => simpa [Node.label] using (Option.some.inj hLabel ▸ hv)
  | _ => simp [Node.label] at hLabel

theorem Assembly.read_bound {H : ℕ} {C : Assembly H} {a b : Node H} {xs : List (Node H)}
    (h : Walk C.Arc a b xs) {v : ℕ} (hv : v ∈ C.read xs) : v < C.vertices := by
  induction h with
  | nil => simp [Assembly.read] at hv
  | cons ha _ ih =>
    obtain ⟨node,hN,hV⟩ := List.mem_filterMap.mp hv
    rcases List.mem_cons.mp hN with rfl | hN
    · exact step_label_bound ha hV
    · exact ih (List.mem_filterMap.mpr ⟨node,hN,hV⟩)

theorem Assembly.unambiguous {H : ℕ} {C : Assembly H} {G : OrderedGraph (Fin C.vertices)}
    (model : ConnectionLanguage C G) {xs ys : List (Node H)}
    (hx : Walk C.Arc .source .sink xs) (hy : Walk C.Arc .source .sink ys) (he : C.read xs = C.read ys) :
    xs = ys := by
  let word : List (Fin C.vertices) := (C.read xs).attach.map
    (fun z => ⟨z.val,C.read_bound hx z.property⟩)
  have hw : word.map Fin.val = C.read xs := by simp [word,List.map_map,Function.comp_def]
  exact C.word_unique model hx hy hw.symm (he.symm.trans hw.symm)

end ConvexLean.CutSchedule.SparseCutRuns
