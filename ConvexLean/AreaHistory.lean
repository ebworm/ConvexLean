import ConvexLean.AreaLayerSpec
import ConvexLean.BoundaryArea

/-! Semantic histories of the area recurrence. The unbounded recurrence
is exactly the union of its fixed-length layers. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

variable {Vertex InputPort OutputPort : Type*}

def Ports.outputLayer (G : Ports Vertex InputPort OutputPort) : Nat → OutputPort → List Vertex → Prop
  | 0, o, vs => vs = [G.depart o]
  | j + 1, o, vs => G.OutputWords (G.InputWords (G.outputLayer j)) false o vs

def Ports.inputLayer (G : Ports Vertex InputPort OutputPort) (j : Nat) : InputPort → List Vertex → Prop :=
  G.InputWords (G.outputLayer j)

def Ports.anyOutput (G : Ports Vertex InputPort OutputPort) (o : OutputPort) (vs : List Vertex) : Prop :=
  ∃ j, G.outputLayer j o vs

def Ports.anyInput (G : Ports Vertex InputPort OutputPort) (i : InputPort) (vs : List Vertex) : Prop :=
  ∃ j, G.inputLayer j i vs

theorem Ports.outputLayer_length (G : Ports Vertex InputPort OutputPort) (j : Nat) (o : OutputPort)
    (vs : List Vertex) (h : G.outputLayer j o vs) : vs.length = j + 1 := by
  induction j generalizing o vs with
  | zero => simp [outputLayer] at h; simp [h]
  | succ j ih =>
    change G.OutputWords (G.InputWords (G.outputLayer j)) false o vs at h
    rcases h with h | ⟨i, _, out, before, _, hBefore, rfl⟩
    · simp at h
    · have hLen := ih out before hBefore
      simp [hLen]

theorem Ports.inputLayer_length (G : Ports Vertex InputPort OutputPort) (j : Nat) (i : InputPort)
    (vs : List Vertex) (h : G.inputLayer j i vs) : vs.length = j + 2 := by
  obtain ⟨o, before, _, hBefore, rfl⟩ := h
  simp [G.outputLayer_length j o before hBefore, Nat.add_assoc]

theorem Ports.outputLayer_tail (G : Ports Vertex InputPort OutputPort) (j : Nat) (o : OutputPort)
    (vs : List Vertex) (h : G.outputLayer j o vs) : ∃ before, vs = before ++ [G.depart o] := by
  cases j with
  | zero => exact ⟨[], h⟩
  | succ j =>
    change G.OutputWords (G.InputWords (G.outputLayer j)) false o vs at h
    rcases h with h | ⟨i, hMatch, _, before, _, _, rfl⟩
    · simp at h
    · exact ⟨before, by rw [G.match_vertex i o hMatch]⟩

theorem Ports.anyInput_unfold (G : Ports Vertex InputPort OutputPort) (i : InputPort) (vs : List Vertex) :
    G.anyInput i vs ↔ G.InputWords G.anyOutput i vs := by
  constructor
  · rintro ⟨j, o, before, hCross, hBefore, rfl⟩
    exact ⟨o, before, hCross, ⟨j, hBefore⟩, rfl⟩
  · rintro ⟨o, before, hCross, ⟨j, hBefore⟩, rfl⟩
    exact ⟨j, o, before, hCross, hBefore, rfl⟩

theorem Ports.anyOutput_unfold (G : Ports Vertex InputPort OutputPort) (o : OutputPort) (vs : List Vertex) :
    G.anyOutput o vs ↔ G.OutputWords G.anyInput true o vs := by
  constructor
  · rintro ⟨j, h⟩
    cases j with
    | zero => exact Or.inl ⟨rfl, h⟩
    | succ j =>
      change G.OutputWords (G.inputLayer j) false o vs at h
      rcases h with h | ⟨i, hMatch, hInput⟩
      · simp at h
      · exact Or.inr ⟨i, hMatch, ⟨j, hInput⟩⟩
  · rintro (⟨_, h⟩ | ⟨i, hMatch, j, hInput⟩)
    · exact ⟨0, h⟩
    · exact ⟨j + 1, Or.inr ⟨i, hMatch, hInput⟩⟩

theorem Ports.outputLayer_initial_best (G : Ports Vertex InputPort OutputPort) (vectors : Vertex → Point)
    (o : OutputPort) : Best vectors (G.depart o) (G.outputLayer 0 o) (some (Prefix.initial (G.depart o))) := by
  refine ⟨rfl, Prefix.initial_valid vectors _, rfl, ?_⟩
  intro vs hv
  change vs = [G.depart o] at hv
  subst vs
  exact le_rfl

theorem chainSum_anchor {n : Nat} (P : Input n) (p : Fin n) (vs : List (Fin n)) :
    chainSum (fun x => P.pt x - P.pt p) vs = PolygonArea.boundaryScore P (p :: vs) := by
  cases vs with
  | nil => simp [chainSum, PolygonArea.boundaryScore, PolygonArea.twiceSignedArea,
      PolygonArea.pathDet, PolygonArea.det, lastFrom, mul_comm]
  | cons v vs =>
    simpa only [chainSum, PolygonArea.boundaryScore, List.map_cons, List.map_map, Function.comp_def] using
      (PolygonArea.twiceSignedArea_fan (P.pt p) (P.pt v) (vs.map P.pt)).symm

private theorem pathDet_use_pairs (u v : Vertex → Point)
    (h : ∀ a b, PolygonArea.det (u a) (u b) = PolygonArea.det (v a) (v b))
    (p : Vertex) (vs : List Vertex) : PolygonArea.pathDet (u p) (vs.map u) = PolygonArea.pathDet (v p) (vs.map v) := by
  induction vs generalizing p with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, PolygonArea.pathDet, h, ih]

theorem chainSum_sheared {n : Nat} (P : Input n) (p : Fin n) (vs : List (Fin n)) :
    chainSum (fun x => (sheared P).pt x - (sheared P).pt p) vs = PolygonArea.boundaryScore P (p :: vs) := by
  rw [← chainSum_anchor P p vs]
  cases vs with
  | nil => rfl
  | cons a as =>
    simp only [chainSum]
    refine pathDet_use_pairs (fun x : Fin n => (sheared P).pt x - (sheared P).pt p)
      (fun x : Fin n => P.pt x - P.pt p) ?_ a as
    intro x y
    rw [PolygonArea.det_translate_eq_orient, PolygonArea.det_translate_eq_orient]
    exact orient_shear _ _ _ _

end ConvexLean.AreaRecurrence
