import ConvexLean.SparseAssembly

/-! Every cut is placed between its two siblings. Allocation order
    handles the auxiliary arcs within each cut. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts OfflineTimeTree QueryAggregates

def phase {H : ℕ} (n : ℕ) : Node H → ℕ
  | .source => 0
  | .sink => 2*n+2
  | .initial v | .arrived v _ | .choice v _ => 2*v+1
  | .auxiliary p => 2*(base p.cut+side p.cut)

def subrank {H : ℕ} : Node H → ℕ
  | .choice _ j => 2+j
  | .arrived .. => 1
  | .auxiliary p => p.id
  | _ => 0

def Advances {H : ℕ} (n : ℕ) (a b : Node H) : Prop :=
  phase n a < phase n b ∨ phase n a = phase n b ∧ subrank a < subrank b

private theorem write_in_program {A : Arrays} (hG : ∀ y x, A.g y = some x → x < A.side)
    {op : Operation} {id : ℕ} (h : (op,some id) ∈ (runCut A).out.records) : op ∈ (program A).out := by
  rw [← runCut_trace A hG]
  exact List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mpr h)

theorem output_before_cut {H n : ℕ} (tables : CutIndex H → Arrays)
    (hSide : ∀ i, (tables i).side = side i) (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side)
    {v : ℕ} (hv : v < n) {p : AtVertex H} (hp : p ∈ (prepare n tables).out.2.leftPorts.getD v []) :
    v < base p.port.cut+side p.port.cut := by
  obtain ⟨hV,i,y,x,id,first,hRecord,rfl⟩ := (prepare_out_mem tables hv).mp hp
  have h := write_in_program (hG i) hRecord
  have hGen := write_generated h
  have hx : x < (tables i).side := (raw_bounded (raw_mem.mpr hGen)).2
  rw [hSide] at hx
  change base i + x = v at hV
  change v < base i + side i
  omega

theorem input_after_cut {H n : ℕ} (tables : CutIndex H → Arrays)
    {v : ℕ} (hv : v < n) {p : AtVertex H} (hp : p ∈ (prepare n tables).out.2.rightPorts.getD v []) :
    base p.port.cut+side p.port.cut ≤ v := by
  obtain ⟨hV,i,y,lo,hi,id,_,rfl⟩ := (prepare_in_mem tables hv).mp hp
  change base i + side i + y = v at hV
  change base i + side i ≤ v
  omega

theorem optionEdge_mem {H : ℕ} {a b c : Node H} {next : Option (Node H)}
    (h : (a,b) ∈ optionEdge c next) : a = c ∧ next = some b := by
  obtain ⟨q,hq,he⟩ := Option.mem_map.mp (Option.mem_toList.mp h)
  obtain ⟨hA,hB⟩ := Prod.mk.inj he
  exact ⟨hA.symm,hB ▸ hq⟩

private theorem choice_advances {H n v j : ℕ} {outs : List (AtVertex H)}
    (hOut : ∀ p ∈ outs, v < base p.port.cut+side p.port.cut) {a b : Node H}
    (h : (a,b) ∈ choices v j outs) : Advances n a b := by
  induction outs generalizing j with
  | nil => simp [choices] at h
  | cons p ps ih =>
    simp only [choices,List.mem_cons,List.mem_append] at h
    rcases h with h | h | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hh := hOut p List.mem_cons_self
      exact Or.inl (by simp only [phase]; omega)
    · cases he : ps.isEmpty with
      | true => simp [he] at h
      | false =>
        have hPair : (a,b) = (.choice v j,.choice v (j+1)) := by simpa [he] using h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hPair
        exact Or.inr ⟨rfl,by simp [subrank]⟩
    · exact ih (fun p hp => hOut p (List.mem_cons_of_mem _ hp)) h

private theorem entry_advances {H n v count : ℕ} {idx : Option ℕ} {a b : Node H}
    (hPhase : phase n a = 2*v+1) (hSub : subrank a < 2)
    (h : (a,b) ∈ optionEdge a (choiceEntry v count idx)) : Advances n a b := by
  have hNext := (optionEdge_mem h).2
  cases idx with
  | none => simp [choiceEntry] at hNext
  | some j =>
    by_cases hj : j < count
    · have hEq : b = .choice v j := by simpa [choiceEntry,hj] using hNext.symm
      subst b
      exact Or.inr ⟨hPhase,by change subrank a < 2+j; omega⟩
    · simp [choiceEntry,hj] at hNext

private theorem input_advances {H n v count : ℕ} {entry : Port H → Option ℕ} {p : AtVertex H}
    (hv : v < n) (hp : base p.port.cut+side p.port.cut ≤ v) {a b : Node H}
    (h : (a,b) ∈ inputEdges v count entry p) : Advances n a b := by
  simp only [inputEdges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h | h) | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact Or.inl (by simp only [phase]; omega)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact Or.inl (by simp only [phase]; omega)
  · have ha := (optionEdge_mem h).1
    subst a
    exact entry_advances rfl (by decide : (1 : ℕ) < 2) h

theorem vertex_advances {H n v : ℕ} (allowShort : Bool) (entry : Port H → Option ℕ)
    {outs ins : List (AtVertex H)} (hv : v < n)
    (hOut : ∀ p ∈ outs, v < base p.port.cut+side p.port.cut)
    (hIn : ∀ p ∈ ins, base p.port.cut+side p.port.cut ≤ v)
    {a b : Node H} (h : (a,b) ∈ vertexEdges allowShort v entry outs ins) : Advances n a b := by
  simp only [vertexEdges,List.mem_append,List.mem_singleton,List.mem_flatMap] at h
  rcases h with (((h | h) | h) | ⟨p,hp,h⟩) | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact Or.inl (by simp [phase])
  · cases allowShort with
    | false => simp at h
    | true =>
      have hEq : (a,b) = (.initial v,.sink) := by simpa using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hEq
      exact Or.inl (by simp only [phase]; omega)
  · have ha := (optionEdge_mem h).1
    subst a
    exact entry_advances rfl (by decide : (0 : ℕ) < 2) h
  · exact input_advances hv (hIn p hp) h
  · exact choice_advances hOut h

theorem assemble_advances {H : ℕ} (n : ℕ) (tables : CutIndex H → Arrays)
    (hSide : ∀ i, (tables i).side = side i) (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side)
    (allowShort : Bool) (entry : ℕ → Port H → Option ℕ) {a b : Node H}
    (h : (a,b) ∈ (assemble n allowShort (prepare n tables).out.1
      (prepare n tables).out.2 entry).out) : Advances n a b := by
  simp only [assemble,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range] at h
  rcases h with (h | ⟨⟨u,v⟩,he,hEq⟩) | ⟨vertex,hv,h⟩
  · cases allowShort with
    | false => simp at h
    | true =>
      have he : (a,b) = (.source,.sink) := by simpa using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inl (by simp [phase])
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hEq
    have hAux := (global_arcs tables).mp he
    have hReplay := runCut_replay (tables v.cut) (hG v.cut)
    exact Or.inr ⟨by simp only [phase,hAux.1],hReplay.forward hAux.2⟩
  · exact vertex_advances allowShort (entry vertex) hv
      (fun _ hp => output_before_cut tables hSide hG hv hp)
      (fun _ hp => input_after_cut tables hv hp) h

def stride {H : ℕ} (es : List (Edge H)) : ℕ :=
  1 + (es.map fun e => max (subrank e.1) (subrank e.2)).foldl max 0

private theorem le_maxFold {xs : List ℕ} {x start : ℕ} (h : x ∈ xs ∨ x ≤ start) :
    x ≤ xs.foldl max start := by
  induction xs generalizing start with
  | nil =>
    simp at h
    exact h
  | cons y ys ih =>
    apply ih
    rcases h with hm | h
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inr (le_max_right _ _)
      · exact Or.inl hm
    · exact Or.inr (h.trans (le_max_left _ _))

theorem stride_bounds {H : ℕ} {es : List (Edge H)} {a b : Node H} (h : (a,b) ∈ es) :
    subrank a < stride es ∧ subrank b < stride es := by
  have hm : max (subrank a) (subrank b) ∈ (es.map fun e => max (subrank e.1) (subrank e.2)) :=
    List.mem_map.mpr ⟨(a,b),h,rfl⟩
  have hM := le_maxFold (start := 0) (Or.inl hm)
  constructor
  · have hA := (le_max_left (subrank a) (subrank b)).trans hM
    unfold stride
    omega
  · have hB := (le_max_right (subrank a) (subrank b)).trans hM
    unfold stride
    omega

def rank {H : ℕ} (n : ℕ) (es : List (Edge H)) (a : Node H) : ℕ :=
  phase n a * stride es + subrank a

theorem rank_advances {H n : ℕ} {es : List (Edge H)} {a b : Node H}
    (h : (a,b) ∈ es) (hAdv : Advances n a b) : rank n es a < rank n es b := by
  obtain ⟨ha,_⟩ := stride_bounds h
  rcases hAdv with hP | ⟨hP,hR⟩
  · have hd := Nat.mul_le_mul_right (stride es) (Nat.succ_le_of_lt hP)
    rw [Nat.succ_mul] at hd
    unfold rank
    omega
  · simp only [rank,hP,Nat.add_lt_add_iff_left,hR]

/-- The assembled arc relation is a labeled DAG even before choosing a
    compact indexing of its vertices. -/
def assembledDAG {H : ℕ} (n : ℕ) (tables : CutIndex H → Arrays)
    (hSide : ∀ i, (tables i).side = side i) (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side)
    (allowShort : Bool) (entry : ℕ → Port H → Option ℕ) : PathRepresentation.LabeledDAG (Node H) ℕ :=
  let R := (prepare n tables).out
  let es := (assemble n allowShort R.1 R.2 entry).out
  ⟨fun a b => (a,b) ∈ es,rank n es,
    fun h => rank_advances h (assemble_advances n tables hSide hG allowShort entry h),
    Node.label,.source,.sink,(by intro he; cases he),rfl,rfl⟩

end ConvexLean.CutSchedule.SparseCutRuns
