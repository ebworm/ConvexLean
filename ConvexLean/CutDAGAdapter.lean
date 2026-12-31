import ConvexLean.CutPorts
import ConvexLean.CliquePrefix
import ConvexLean.EmptyDagSolve
import Mathlib.Logic.Equiv.Fin.Basic

/-! Semantic assembly of scheduled ports. A port class can be named by any
    one of its incident vertices. The contracted DAG uses those names
    and emits only clique words containing at least two terrain vertices. -/
noncomputable section
namespace ConvexLean.CutDAGAdapter

open PathRepresentation OrderedGraph CliquePrefix
variable {n : ℕ} {G : OrderedGraph (Fin n)}

structure PortCodes (G : OrderedGraph (Fin n)) (I O : Type*) where
  input : Fin n → Fin n → I
  output : Fin n → Fin n → O
  same_row : ∀ {x x' v}, G.edge x v → G.edge x' v → input v x = input v x' → G.SameRow v x x'
  same_column : ∀ {v w w'}, G.edge v w → G.edge v w' → output v w = output v w' → G.SameColumn v w w'

private def classNeighbors {C : Type*} (owns : Fin n → Fin n → Prop) (code : Fin n → Fin n → C)
    (v u : Fin n) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun z => owns v z ∧ code v z = code v u

private theorem mem_classNeighbors {C : Type*} (owns : Fin n → Fin n → Prop) (code : Fin n → Fin n → C)
    (v u z : Fin n) : z ∈ classNeighbors owns code v u ↔ owns v z ∧ code v z = code v u := by
  classical
  simp [classNeighbors]

private def representative {C : Type*} (owns : Fin n → Fin n → Prop) (code : Fin n → Fin n → C)
    (v u : Fin n) : Fin n :=
  if h : (classNeighbors owns code v u).Nonempty then (classNeighbors owns code v u).min' h else u

private theorem representative_code {C : Type*} (owns : Fin n → Fin n → Prop) (code : Fin n → Fin n → C)
    {v u : Fin n} (h : owns v u) : code v (representative owns code v u) = code v u := by
  have hm : u ∈ classNeighbors owns code v u := (mem_classNeighbors _ _ _ _ _).mpr ⟨h,rfl⟩
  have hNon : (classNeighbors owns code v u).Nonempty := ⟨u,hm⟩
  have hr := (mem_classNeighbors owns code v u _).mp (Finset.min'_mem _ hNon)
  simpa [representative, hNon] using hr.2

def PortCodes.groups {I O : Type*} (P : PortCodes G I O) : Groups G where
  input := representative (fun v x => G.edge x v) P.input
  output := representative G.edge P.output
  same_row := by
    intro x x' v w hx hx' hv he
    have h₁ := representative_code (fun v x => G.edge x v) P.input hx
    have h₂ := representative_code (fun v x => G.edge x v) P.input hx'
    exact P.same_row hx hx' (h₁.symm.trans ((congrArg (P.input v) he).trans h₂)) w hv
  same_column := by
    intro x v w w' hx hw hw' he
    have h₁ := representative_code G.edge P.output hw
    have h₂ := representative_code G.edge P.output hw'
    exact P.same_column hw hw' (h₁.symm.trans ((congrArg (P.output v) he).trans h₂)) x hx

def ValidStop : Node n → Node n → Prop
  | .arrived .., .sink => True
  | _, .sink => False
  | _, _ => True

def PolygonStep (g : Groups G) (a b : Node n) : Prop := Step g a b ∧ ValidStop a b

theorem PolygonStep.rank {g : Groups G} {a b : Node n} (h : PolygonStep g a b) : a.rank < b.rank :=
  step_rank g h.1

private theorem polygon_forget {g : Groups G} {u v : Node n} {nodes : List (Node n)}
    (h : Walk (PolygonStep g) u v nodes) : Walk (Step g) u v nodes := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons ha.1 ih

private theorem polygon_from_arrival {g : Groups G} {u target : Node n} {xs : List (Node n)}
    (h : Walk (Step g) u target xs) (hu : ∃ v i, u = .arrived v i) :
    Walk (PolygonStep g) u target xs := by
  induction h with
  | nil => exact .nil _
  | @cons a b c _ hStep hTail ih =>
    obtain ⟨v,i,rfl⟩ := hu
    cases hStep with
    | stopArrived =>
      cases hTail with
      | nil => exact .cons ⟨.stopArrived _ _, trivial⟩ (.nil _)
      | cons hArc _ => cases hArc
    | fromArrived h₁ h₂ h₃ => exact .cons ⟨.fromArrived h₁ h₂ h₃, trivial⟩ (ih ⟨_,_,rfl⟩)

theorem polygon_language (g : Groups G) (hX : G.Capped) (word : List (Fin n)) :
    (∃ xs, Walk (PolygonStep g) .source .sink xs ∧ (dag g).read xs = word) ↔
      2 ≤ word.length ∧ G.Clique word := by
  constructor
  · rintro ⟨xs, hPath, hRead⟩
    obtain ⟨w, rfl, hClique⟩ := (path_iff g hX xs).mp (polygon_forget hPath)
    rw [read_wordNodes] at hRead
    subst word
    refine ⟨?_, hClique⟩
    cases w with
    | nil =>
      cases hPath with
      | cons ha _ => exact (False.elim ha.2)
    | cons v vs =>
      cases vs with
      | nil =>
        cases hPath with
        | cons _ ht =>
          cases ht with
          | cons ha _ => exact (False.elim ha.2)
      | cons w ws => simp
  · rintro ⟨hl, hClique⟩
    have h := (path_iff g hX (wordNodes g word)).mpr ⟨word, rfl, hClique⟩
    refine ⟨wordNodes g word, ?_, read_wordNodes g word⟩
    cases word with
    | nil => simp at hl
    | cons v vs =>
      cases vs with
      | nil => simp at hl
      | cons w ws =>
        change Walk (Step g) .source .sink (.initial v :: .arrived w (g.input w v) :: restNodes g w ws) at h
        cases h with
        | cons h₁ hTail =>
          cases hTail with
          | cons h₂ hRest => exact .cons ⟨h₁,trivial⟩ (.cons ⟨h₂,trivial⟩ (polygon_from_arrival hRest ⟨w,_,rfl⟩))

def indexed {m : ℕ} (g : Groups G) (order : Fin m ≃ Node n)
    (hOrder : ∀ {a b}, PolygonStep g a b → order.symm a < order.symm b) : DagDP.Indexed m := by
  classical
  let next := fun a : Fin m => (List.finRange m).filter (fun b => decide (PolygonStep g (order a) (order b)))
  refine ⟨next, ?_, fun a => List.nodup_finRange m |>.sublist List.filter_sublist⟩
  intro a b h
  have he : PolygonStep g (order a) (order b) := of_decide_eq_true (List.mem_filter.mp h).2
  simpa using hOrder he

theorem indexed_arc {m : ℕ} (g : Groups G) (order : Fin m ≃ Node n)
    (hOrder : ∀ {a b}, PolygonStep g a b → order.symm a < order.symm b) {a b : Fin m} :
    (indexed g order hOrder).Arc a b ↔ PolygonStep g (order a) (order b) := by
  classical
  simp [indexed, DagDP.Indexed.Arc]

theorem walk_from_index {m : ℕ} {g : Groups G} {order : Fin m ≃ Node n}
    {hOrder : ∀ {a b}, PolygonStep g a b → order.symm a < order.symm b} {u v : Fin m} {xs : List (Fin m)}
    (h : Walk (indexed g order hOrder).Arc u v xs) :
    Walk (PolygonStep g) (order u) (order v) (xs.map order) := by
  induction h with
  | nil => exact .nil _
  | cons ha ht ih => exact .cons ((indexed_arc _ _ _).mp ha) ih

theorem walk_to_index {m : ℕ} {g : Groups G} {order : Fin m ≃ Node n}
    {hOrder : ∀ {a b}, PolygonStep g a b → order.symm a < order.symm b} {u v : Node n} {xs : List (Node n)}
    (h : Walk (PolygonStep g) u v xs) :
    Walk (indexed g order hOrder).Arc (order.symm u) (order.symm v) (xs.map order.symm) := by
  induction h with
  | nil => exact .nil _
  | cons ha ht ih => exact .cons ((indexed_arc _ _ _).mpr (by simpa using ha)) ih

theorem indexed_read {m N : ℕ} {P : Input N} {p : Fin N} (g : Groups G)
    (order : Fin m ≃ Node n) (verts : Fin n ≃ Projection.RightVertex P p) (xs : List (Fin m)) :
    (order.symm Node.source :: xs).filterMap (fun a => (Node.label (order a)).map verts) =
      ((dag g).read (xs.map order)).map verts := by
  simp only [List.filterMap_cons, Equiv.apply_symm_apply, Node.label, Option.map_none, Option.toList_none,
    List.nil_append, LabeledDAG.read, dag, List.filterMap_map, List.map_filterMap, Function.comp_def]

/-- Package a topologically indexed contracted graph for the anchored
    polygon reducer. Instantiating the two equivalences determines the
    vertex order and the finite indexing of the contracted nodes. -/
def anchorOfContracted {m N : ℕ} (P : Input N) (p : Fin N) (g : Groups G) (hX : G.Capped)
    (order : Fin m ≃ Node n) (hOrder : ∀ {a b}, PolygonStep g a b → order.symm a < order.symm b)
    (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), G.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    EmptyDagSolve.AnchorDAG P p := by
  refine ⟨m, indexed g order hOrder, order.symm .source, order.symm .sink,
    fun a => (Node.label (order a)).map verts, ?_⟩
  intro qs
  constructor
  · rintro ⟨xs, hPath, hRead⟩
    have hWalk := walk_from_index hPath
    have hPath' : Walk (PolygonStep g) .source .sink (xs.map order) := by simpa using hWalk
    let word := (dag g).read (xs.map order)
    obtain ⟨hLen, hC⟩ := (polygon_language g hX word).mp ⟨_, hPath', rfl⟩
    have hEq : word.map verts = qs := (indexed_read g order verts xs).symm.trans hRead
    rw [← hEq, List.length_map]
    exact ⟨hLen, (hLanguage word).mp hC⟩
  · rintro ⟨hLen, hC⟩
    let word := qs.map verts.symm
    have hEq : word.map verts = qs := by simp [word, List.map_map, Function.comp_def]
    have hC' : G.Clique word := (hLanguage word).mpr (hEq.symm ▸ hC)
    have hLen' : 2 ≤ word.length := by simpa [word] using hLen
    obtain ⟨xs, hx, hr⟩ := (polygon_language g hX word).mpr ⟨hLen', hC'⟩
    let nodes := xs.map order.symm
    have hNodes : nodes.map order = xs := by simp [nodes, List.map_map, Function.comp_def]
    refine ⟨nodes, walk_to_index (hOrder := hOrder) hx, ?_⟩
    exact (indexed_read g order verts nodes).trans (by rw [hNodes, hr, hEq])

def nodeShape (n : ℕ) : Node n ≃ Unit ⊕ ((Fin n × Fin (n+1)) ⊕ Unit) where
  toFun
    | .source => .inl ()
    | .sink => .inr (.inr ())
    | .initial v => .inr (.inl (v, 0))
    | .arrived v i => .inr (.inl (v, i.succ))
  invFun
    | .inl _ => .source
    | .inr (.inr _) => .sink
    | .inr (.inl (v,i)) => Fin.cases (.initial v) (.arrived v) i
  left_inv := by intro u; cases u <;> simp [Fin.cases_zero, Fin.cases_succ]
  right_inv := by
    rintro (_ | ⟨v,i⟩ | _)
    · rfl
    · refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    · rfl

def nodeCode (n : ℕ) : Node n ≃ Fin (1 + (n * (n+1) + 1)) :=
  (nodeShape n).trans ((Equiv.sumCongr finOneEquiv.symm
    ((Equiv.sumCongr finProdFinEquiv finOneEquiv.symm).trans finSumFinEquiv)).trans finSumFinEquiv)

theorem nodeCode_source (n : ℕ) : (nodeCode n .source).val = 0 := rfl

theorem nodeCode_sink (n : ℕ) : (nodeCode n .sink).val = 1 + n * (n+1) := by
  simp [nodeCode, nodeShape, finSumFinEquiv, finOneEquiv]

theorem nodeCode_initial (v : Fin n) : (nodeCode n (.initial v)).val = 1 + (n+1) * v.val := by
  simp [nodeCode, nodeShape, finSumFinEquiv, finProdFinEquiv]

theorem nodeCode_arrived (v i : Fin n) : (nodeCode n (.arrived v i)).val = 1 + (i.val+1) + (n+1) * v.val := by
  change 1 + ((i.val+1) + (n+1) * v.val) = _
  omega

private theorem vertexBand {v w : Fin n} (h : v < w) : (n+1) * v.val + (n+1) ≤ (n+1) * w.val := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)

private theorem vertexBand_last (v : Fin n) : (n+1) * v.val + (n+1) ≤ n * (n+1) := by
  rw [← Nat.mul_succ, Nat.mul_comm n (n+1)]
  exact Nat.mul_le_mul_left _ v.isLt

theorem nodeCode_advances (g : Groups G) {a b : Node n} (h : PolygonStep g a b) :
    nodeCode n a < nodeCode n b := by
  apply Fin.lt_iff_val_lt_val.mpr
  cases h.1 with
  | empty => simp [nodeCode_source, nodeCode_sink]
  | start v => simp [nodeCode_source, nodeCode_initial]
  | stopInitial v =>
    have hV := vertexBand_last v
    rw [nodeCode_initial, nodeCode_sink]
    omega
  | stopArrived v i =>
    have hV := vertexBand_last v
    have hi := i.isLt
    rw [nodeCode_arrived, nodeCode_sink]
    omega
  | @fromInitial v w he =>
    have hB := vertexBand (G.edge_lt he)
    rw [nodeCode_initial, nodeCode_arrived]
    omega
  | @fromArrived x v w h₁ h₂ h₃ =>
    have hB := vertexBand (G.edge_lt h₂)
    have hi := (g.input v x).isLt
    rw [nodeCode_arrived, nodeCode_arrived]
    omega

def terrainIndex {N : ℕ} (P : Input N) (p : Fin N) (hGP : Projection.GeneralPosition P) :
    @OrderIso (Fin (Nat.card (Projection.RightVertex P p))) (Projection.RightVertex P p)
      inferInstance (Projection.terrainOrder P p hGP).toLE := by
  letI : LinearOrder (Projection.RightVertex P p) := Projection.terrainOrder P p hGP
  letI := Fintype.ofFinite (Projection.RightVertex P p)
  exact Fintype.orderIsoFinOfCardEq (Projection.RightVertex P p)
    (show Fintype.card (Projection.RightVertex P p) = Nat.card (Projection.RightVertex P p) from
      Nat.card_eq_fintype_card.symm)

theorem terrainIndex_lt {N : ℕ} (P : Input N) (p : Fin N) (hGP : Projection.GeneralPosition P)
    {a b : Fin (Nat.card (Projection.RightVertex P p))} :
    (Projection.terrainPoint P p (terrainIndex P p hGP a)).1 <
      (Projection.terrainPoint P p (terrainIndex P p hGP b)).1 ↔ a < b :=
  @OrderIso.lt_iff_lt _ _ inferInstance (Projection.terrainOrder P p hGP).toPreorder
    (terrainIndex P p hGP) a b

def rankedTerrain {N : ℕ} (P : Input N) (p : Fin N) (hGP : Projection.GeneralPosition P) :
    OrderedGraph (Fin (Nat.card (Projection.RightVertex P p))) :=
  ⟨fun a b => Projection.Visible P p (terrainIndex P p hGP a) (terrainIndex P p hGP b),
    fun h => (terrainIndex_lt P p hGP).mp h.1⟩

theorem rankedTerrain_capped {N : ℕ} (P : Input N) (p : Fin N) (hGP : Projection.GeneralPosition P) :
    (rankedTerrain P p hGP).Capped := by
  intro a b c d hab hbc hcd hac hbd
  exact Projection.visible_x ((terrainIndex_lt P p hGP).mpr hab) ((terrainIndex_lt P p hGP).mpr hbc)
    ((terrainIndex_lt P p hGP).mpr hcd) hac hbd

theorem rankedTerrain_clique {N : ℕ} (P : Input N) (p : Fin N) (hGP : Projection.GeneralPosition P)
    (word : List (Fin (Nat.card (Projection.RightVertex P p)))) :
    (rankedTerrain P p hGP).Clique word ↔ Projection.TerrainClique (word.map (terrainIndex P p hGP)) := by
  unfold OrderedGraph.Clique Projection.TerrainClique
  rw [List.pairwise_map]
  rfl

def prepareAnchor {N : ℕ} (P : Input N) (p : Fin N) (hGP : Projection.GeneralPosition P) {I O : Type*}
    (codes : PortCodes (rankedTerrain P p hGP) I O) : EmptyDagSolve.AnchorDAG P p :=
  anchorOfContracted P p codes.groups (rankedTerrain_capped P p hGP) (nodeCode _).symm
    (fun h => nodeCode_advances codes.groups h) (terrainIndex P p hGP).toEquiv (rankedTerrain_clique P p hGP)

def singletonPorts (G : OrderedGraph (Fin n)) : PortCodes G (Fin n) (Fin n) where
  input := fun _ x => x
  output := fun _ w => w
  same_row := by intro x x' v _ _ h; subst x'; intro w hw; rfl
  same_column := by intro v w w' _ _ h; subst w'; intro x hx; rfl

private theorem representative_identity (owns : Fin n → Fin n → Prop) (v u : Fin n) :
    representative owns (fun _ z => z) v u = u := by
  by_cases h : owns v u
  · exact representative_code owns (fun _ z => z) h
  · have hn : ¬ (classNeighbors owns (fun _ z => z) v u).Nonempty := by
      rintro ⟨z,hz⟩
      obtain ⟨hZ,rfl⟩ := (mem_classNeighbors owns (fun _ z => z) v u z).mp hz
      exact h hZ
    simp [representative, hn]

theorem singletonPorts_input_eq (G : OrderedGraph (Fin n)) (v x : Fin n) :
    (singletonPorts G).groups.input v x = x := representative_identity (fun v x => G.edge x v) v x

theorem singletonPorts_output_eq (G : OrderedGraph (Fin n)) (v w : Fin n) :
    (singletonPorts G).groups.output v w = w := representative_identity G.edge v w

/-- The semantic dense baseline instantiates each port group by a single
    neighbor. Prepared cut ports can supply coarser verified classes. -/
def prepareAnchorDense {N : ℕ} (P : Input N) (p : Fin N) (hGP : Projection.GeneralPosition P) :
    EmptyDagSolve.AnchorDAG P p :=
  prepareAnchor P p hGP (singletonPorts (rankedTerrain P p hGP))

end ConvexLean.CutDAGAdapter
