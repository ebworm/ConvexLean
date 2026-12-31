import ConvexLean.SparseAssembly

/-! A structural description of every generated arc. This relation is
    used for reasoning about paths without unfolding list construction. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts

def Lists.outputs {H : ℕ} (L : Lists H) (v : ℕ) := L.leftPorts.getD v []
def Lists.inputs {H : ℕ} (L : Lists H) (v : ℕ) := L.rightPorts.getD v []

inductive Step {H : ℕ} (n : ℕ) (allowShort : Bool) (runs : List (Result H)) (L : Lists H)
    (entry : ℕ → Port H → Option ℕ) : Node H → Node H → Prop
  | empty : allowShort = true → Step n allowShort runs L entry .source .sink
  | init {v} : v < n → Step n allowShort runs L entry .source (.initial v)
  | stopInit {v} : v < n → allowShort = true → Step n allowShort runs L entry (.initial v) .sink
  | startChoice {v} : v < n → 0 < (L.outputs v).length →
      Step n allowShort runs L entry (.initial v) (.choice v 0)
  | nextChoice {v j} : v < n → j+1 < (L.outputs v).length →
      Step n allowShort runs L entry (.choice v j) (.choice v (j+1))
  | exitChoice {v j p} : v < n → (L.outputs v)[j]? = some p →
      Step n allowShort runs L entry (.choice v j) (.auxiliary p.port)
  | internal {a b} : (a,b) ∈ (allArcs runs).out →
      Step n allowShort runs L entry (.auxiliary a) (.auxiliary b)
  | emit {v p} : v < n → p ∈ L.inputs v →
      Step n allowShort runs L entry (.auxiliary p.port) (.arrived v p.port)
  | stopArrived {v p} : v < n → p ∈ L.inputs v →
      Step n allowShort runs L entry (.arrived v p.port) .sink
  | useEntry {v p j} : v < n → p ∈ L.inputs v → entry v p.port = some j → j < (L.outputs v).length →
      Step n allowShort runs L entry (.arrived v p.port) (.choice v j)

theorem optionEdge_iff {H : ℕ} {a b c : Node H} {d : Option (Node H)} :
    (a,b) ∈ optionEdge c d ↔ a = c ∧ d = some b := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Option.mem_map.mp (Option.mem_toList.mp h)
    obtain ⟨hA,hB⟩ := Prod.mk.inj he
    exact ⟨hA.symm,hB ▸ hq⟩
  · rintro ⟨rfl,rfl⟩
    simp [optionEdge]

theorem choiceEntry_iff {H v count : ℕ} {i : Option ℕ} {node : Node H} :
    choiceEntry v count i = some node ↔ ∃ j, i = some j ∧ j < count ∧ node = .choice v j := by
  cases i with
  | none => simp [choiceEntry]
  | some j =>
    by_cases h : j < count <;> simp [choiceEntry,h,eq_comm]

theorem choices_iff {H : ℕ} {v start : ℕ} {outs : List (AtVertex H)} {a b : Node H} :
    (a,b) ∈ choices v start outs ↔
      (∃ j p, outs[j]? = some p ∧ a = .choice v (start+j) ∧ b = .auxiliary p.port) ∨
      (∃ j, j+1 < outs.length ∧ a = .choice v (start+j) ∧ b = .choice v (start+j+1)) := by
  induction outs generalizing start with
  | nil => simp [choices]
  | cons p ps ih =>
    simp only [choices,List.mem_cons,List.mem_append,ih]
    constructor
    · rintro (h | h | h | h)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact Or.inl ⟨0,p,rfl,by simp,rfl⟩
      · cases he : ps.isEmpty with
        | true => simp [he] at h
        | false =>
          have hp : 0 < ps.length := by cases ps <;> simp_all
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (.choice v start,.choice v (start+1)) from
            by simpa [he] using h)
          exact Or.inr ⟨0,by simp; omega,by simp,by simp⟩
      · obtain ⟨j,q,hq,ha,hb⟩ := h
        exact Or.inl ⟨j+1,q,hq,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha,hb⟩
      · obtain ⟨j,hJ,ha,hb⟩ := h
        exact Or.inr ⟨j+1,by simp; omega,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha,
          by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb⟩
    · rintro (⟨j,q,hq,ha,hb⟩ | ⟨j,hJ,ha,hb⟩)
      · cases j with
        | zero =>
          have hP : p = q := Option.some.inj hq
          subst q
          exact Or.inl (Prod.ext (by simpa using ha) hb)
        | succ j =>
          exact Or.inr (Or.inr (Or.inl ⟨j,q,hq,
            by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha,hb⟩))
      · cases j with
        | zero =>
          have hp : ps.isEmpty = false := by
            cases ps with
            | nil => simp at hJ
            | cons x xs => rfl
          have hPair : (a,b) = (.choice v start,.choice v (start+1)) :=
            Prod.ext (by simpa using ha) (by simpa using hb)
          exact Or.inr (Or.inl (by simp [hp,hPair]))
        | succ j =>
          exact Or.inr (Or.inr (Or.inr ⟨j,by simp at hJ; omega,
            by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha,
            by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb⟩))

theorem arc_iff_step {H n : ℕ} (allowShort : Bool) (runs : List (Result H)) (L : Lists H)
    (entry : ℕ → Port H → Option ℕ) {a b : Node H} :
    (a,b) ∈ (assemble n allowShort runs L entry).out ↔ Step n allowShort runs L entry a b := by
  simp only [assemble,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ((h | ⟨⟨u,v⟩,hm,he⟩) | ⟨v,hv,h⟩)
    · cases allowShort with
      | false => simp at h
      | true =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (.source,.sink) from by simpa using h)
        exact .empty rfl
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact .internal hm
    · simp only [vertexEdges,List.mem_append,List.mem_singleton,List.mem_flatMap] at h
      rcases h with (((h | h) | h) | ⟨p,hp,h⟩) | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact .init hv
      · cases allowShort with
        | false => simp at h
        | true =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (.initial v,.sink) from by simpa using h)
          exact .stopInit hv rfl
      · obtain ⟨rfl,hN⟩ := optionEdge_iff.mp h
        obtain ⟨j,hJ,hB,rfl⟩ := choiceEntry_iff.mp hN
        obtain rfl := (Option.some.inj hJ).symm
        exact .startChoice hv hB
      · simp only [inputEdges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with (h | h) | h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact .emit hv hp
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact .stopArrived hv hp
        · obtain ⟨rfl,hN⟩ := optionEdge_iff.mp h
          obtain ⟨j,hE,hJ,rfl⟩ := choiceEntry_iff.mp hN
          exact .useEntry hv hp hE hJ
      · rcases choices_iff.mp h with ⟨j,p,hJ,rfl,rfl⟩ | ⟨j,hJ,rfl,rfl⟩
        · exact .exitChoice hv (by simpa [Lists.outputs] using hJ)
        · exact .nextChoice hv (by simpa [Lists.outputs] using hJ)
  · intro h
    cases h with
    | empty hs => exact Or.inl (Or.inl (by simp [hs]))
    | init hv => exact Or.inr ⟨_,hv,by simp [vertexEdges]⟩
    | stopInit hv hs => exact Or.inr ⟨_,hv,by simp [vertexEdges,hs]⟩
    | startChoice hv hCount =>
      exact Or.inr ⟨_,hv,by simp [vertexEdges,optionEdge_iff,choiceEntry_iff,Lists.outputs] at hCount ⊢; tauto⟩
    | nextChoice hv hJ =>
      refine Or.inr ⟨_,hv,List.mem_append_right _ (choices_iff.mpr (Or.inr ⟨_,hJ,by simp,by simp⟩))⟩
    | exitChoice hv hJ =>
      refine Or.inr ⟨_,hv,List.mem_append_right _ (choices_iff.mpr (Or.inl ⟨_,_,hJ,by simp,rfl⟩))⟩
    | internal hm => exact Or.inl (Or.inr ⟨_,hm,rfl⟩)
    | emit hv hp =>
      exact Or.inr ⟨_,hv,List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,hp,by simp [inputEdges]⟩))⟩
    | stopArrived hv hp =>
      exact Or.inr ⟨_,hv,List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,hp,by simp [inputEdges]⟩))⟩
    | useEntry hv hp he hj =>
      exact Or.inr ⟨_,hv,List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,hp,by simp [inputEdges,optionEdge_iff,choiceEntry_iff,he,Lists.outputs] at hj ⊢; exact hj⟩))⟩

end ConvexLean.CutSchedule.SparseCutRuns
