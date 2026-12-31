import ConvexLean.AreaHistoryPorts

/-! The executable layer indexes select the corresponding fixed-length
histories. Unrestricted mode keeps the union of all reachable histories. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open CutSchedule.SparseCutRuns (Assembly)
open Projection (RightVertex indices)

variable {Vertex InputPort OutputPort : Type*}

def Ports.runtimeOutput (G : Ports Vertex InputPort OutputPort) :
    Option Nat → Nat → OutputPort → List Vertex → Prop
  | none, _ => G.anyOutput
  | some _, j => G.outputLayer j

def Ports.runtimeInput (G : Ports Vertex InputPort OutputPort) :
    Option Nat → Nat → InputPort → List Vertex → Prop
  | none, _ => G.anyInput
  | some _, 0 => fun _ _ => False
  | some _, j+1 => G.inputLayer j

theorem Ports.runtimeOutput_step (G : Ports Vertex InputPort OutputPort) (size : Option Nat) (j : Nat)
    (o : OutputPort) (word : List Vertex) :
    G.runtimeOutput size j o word ↔
      G.OutputWords (G.runtimeInput size j) (size.isNone || j == 0) o word := by
  cases size with
  | none => exact G.anyOutput_unfold o word
  | some k =>
    cases j with
    | zero => simp [runtimeOutput, runtimeInput, outputLayer, OutputWords]
    | succ j => rfl

theorem Ports.runtimeInput_step (G : Ports Vertex InputPort OutputPort) (size : Option Nat) (j : Nat)
    (hActive : (size.isSome && j == 0) = false) (i : InputPort) (word : List Vertex) :
    G.runtimeInput size j i word ↔ G.InputWords (G.runtimeOutput size (if size.isNone then j else j-1)) i word := by
  cases size with
  | none => exact G.anyInput_unfold i word
  | some k =>
    cases j with
    | zero => simp at hActive
    | succ j => rfl

variable {H n : Nat}

theorem arrivalWords_identify (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat)
    (uniqueRank : ∀ u v : Fin C.vertices, ∀ a ∈ C.ports.inputs u.val, a ∈ C.ports.inputs v.val → u = v)
    (i : ArrivingPort C) (word : List (Fin n)) :
    arrivalWords P p C verts size i.physical word ↔
      inputHistory C (fun v => (verts v).val) i word ∧ AreaExhaustive.permits size (p :: word).length := by
  constructor
  · rintro ⟨u, v, link, ranks, hPort, hArrival, hSize, hWord⟩
    have hRank : v = i.rank := uniqueRank v i.rank link.inPort link.inAt (hPort.symm ▸ i.retained)
    subst v
    exact ⟨⟨u, link, ranks, hPort, hArrival, by simpa only [indices, List.map_map, Function.comp_def] using hWord⟩, hSize⟩
  · rintro ⟨⟨u, link, ranks, hPort, hArrival, hWord⟩, hSize⟩
    exact ⟨u, i.rank, link, ranks, hPort, hArrival, hSize, by simpa only [indices, List.map_map, Function.comp_def] using hWord⟩

theorem runtimeInput_finish (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat)
    (hSize : ∀ k, size = some k → 3 ≤ k)
    (uniqueRank : ∀ u v : Fin C.vertices, ∀ a ∈ C.ports.inputs u.val, a ∈ C.ports.inputs v.val → u = v)
    (i : ArrivingPort C) (word : List (Fin n)) :
    (physicalPorts C (fun v => (verts v).val)).runtimeInput size (layerCount size - 1) i word ↔
      arrivalWords P p C verts size i.physical word := by
  rw [arrivalWords_identify P p C verts size uniqueRank i word]
  cases size with
  | none =>
    simpa only [Ports.runtimeInput, AreaExhaustive.permits, and_true] using
      inputHistory_any_iff C (fun v => (verts v).val) i word
  | some k =>
    have hk := hSize k rfl
    have hLayer : layerCount (some k) - 1 = (k - 3) + 1 := by simp only [layerCount]; omega
    rw [hLayer]
    simp only [Ports.runtimeInput, AreaExhaustive.permits, List.length_cons, inputHistory_layer_iff]
    constructor <;> rintro ⟨hHist, hLen⟩ <;> exact ⟨hHist, by omega⟩

theorem finishTerrain_optimal_histories (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat)
    (hSize : ∀ k, size = some k → 3 ≤ k)
    (uniqueRank : ∀ u v : Fin C.vertices, ∀ a ∈ C.ports.inputs u.val, a ∈ C.ports.inputs v.val → u = v)
    {G : OrderedGraph (Fin C.vertices)} (hX : G.Capped) (hShort : C.short = false)
    (model : CutSchedule.SparseCutRuns.ConnectionLanguage C G)
    (hClique : ∀ word, G.Clique word ↔ Projection.TerrainClique (word.map verts))
    (prep : CutSchedule.SparseLiveAssembly.Prepared H) (hPorts : prep.ports = C.ports)
    (hRows : C.ports.rightPorts.size = C.vertices) (states : AreaState n)
    (hValid : ∀ i : ArrivingPort C, Best (fun v => (sheared P).pt v - (sheared P).pt p) (verts i.rank).val
      ((physicalPorts C (fun v => (verts v).val)).runtimeInput size (layerCount size - 1) i)
      (getPort prep (states.getD (layerCount size - 1) #[]) i.physical.port)) :
    EmptyDagSolve.MatchesScores ((finishTerrain prep size states).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P (sheared P) size [p]) := by
  apply finishTerrain_represented P p C verts size hX hShort model hClique prep hPorts states
  intro a hPort
  rw [hPorts] at hPort
  obtain ⟨row, hRow, hIn⟩ := List.mem_flatten.mp hPort
  obtain ⟨idx, hIdx⟩ := List.mem_iff_getElem?.mp hRow
  have hLt : idx < C.vertices := by
    simpa only [Array.length_toList, hRows] using (List.getElem?_eq_some_iff.mp hIdx).1
  have he : C.ports.rightPorts.getD idx [] = row := by
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hIdx, Option.getD_some]
  let i : ArrivingPort C := ⟨⟨idx, hLt⟩, a, by change a ∈ C.ports.rightPorts.getD idx []; rwa [he]⟩
  apply bestArrival_matches P p C verts size a (verts i.rank).val
  have hw : (physicalPorts C (fun v => (verts v).val)).runtimeInput size (layerCount size - 1) i =
      arrivalWords P p C verts size a := by
    funext word
    exact propext (runtimeInput_finish P p C verts size hSize uniqueRank i word)
  have h := hValid i
  rwa [hw] at h

end ConvexLean.AreaRecurrence
