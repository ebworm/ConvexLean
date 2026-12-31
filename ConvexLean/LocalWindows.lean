import ConvexLean.StartPreservation
import ConvexLean.FastChains

/-! Materialize a rank window as a genuine smaller input. In this module
    the input indices are already their horizontal ranks. -/
noncomputable section
namespace ConvexLean.StartWindows

open ChainReplacement (Edge Feasible Increasing Threshold key lastSlope)
open Scan (Path)

variable {n w : Nat}

structure Slice (n : Nat) where
  start : Nat
  count : Nat
  bound : start + count ≤ n

def Slice.points (W : Slice n) : Finset (Fin n) :=
  Finset.univ.filter fun u => W.start ≤ u.val ∧ u.val < W.start + W.count

def Slice.embed (W : Slice n) (j : Fin W.count) : Fin n :=
  ⟨W.start + j.val, by have h := W.bound; have hj := j.isLt; omega⟩

theorem Slice.embed_injective (W : Slice n) : Function.Injective W.embed := by
  intro i j h
  apply Fin.ext
  have hEq := congrArg Fin.val h
  change W.start + i.val = W.start + j.val at hEq
  omega

theorem Slice.embed_mem (W : Slice n) (j : Fin W.count) : W.embed j ∈ W.points := by
  simp [Slice.points, Slice.embed, Nat.add_lt_add_left j.isLt]

def Slice.project (W : Slice n) (u : Fin n) (hu : u ∈ W.points) : Fin W.count :=
  ⟨u.val - W.start, by
    have ⟨hlo, hhi⟩ : W.start ≤ u.val ∧ u.val < W.start + W.count := by simpa [Slice.points] using hu
    omega⟩

@[simp] theorem Slice.embed_project (W : Slice n) (u : Fin n) (hu : u ∈ W.points) :
    W.embed (W.project u hu) = u := by
  apply Fin.ext
  have ⟨hlo, _⟩ : W.start ≤ u.val ∧ u.val < W.start + W.count := by simpa [Slice.points] using hu
  change W.start + (u.val - W.start) = u.val
  omega

@[simp] theorem Slice.project_embed (W : Slice n) (j : Fin W.count) :
    W.project (W.embed j) (W.embed_mem j) = j := W.embed_injective (W.embed_project _ _)

def rankSlice (width : Nat) (p : Fin n) : Slice n :=
  let first := (p.val / width) * width
  ⟨first, min (2 * width) (n - first), by
    have hf : first ≤ p.val := by
      dsimp [first]
      simpa [Nat.mul_comm] using Nat.div_mul_le_self p.val width
    have hP := p.isLt
    have hm := Nat.min_le_right (2 * width) (n - first)
    omega⟩

theorem rankSlice_points (width : Nat) (p : Fin n) (hWidth : 0 < width) :
    (rankSlice width p).points = window (Fin.val : Fin n → Nat) width p := by
  apply Finset.ext
  intro u
  have hSlice : u ∈ (rankSlice width p).points ↔
      (p.val / width) * width ≤ u.val ∧
        u.val < (p.val / width) * width + min (2 * width) (n - (p.val / width) * width) := by
    rw [Slice.points, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hWindow : u ∈ window (Fin.val : Fin n → Nat) width p ↔
      p.val / width ≤ u.val / width ∧ u.val / width ≤ p.val / width + 1 := by simp [window]
  rw [hSlice, hWindow]
  have hLo : p.val / width ≤ u.val / width ↔ (p.val / width) * width ≤ u.val :=
    Nat.le_div_iff_mul_le hWidth
  have hNeg : p.val / width + 2 ≤ u.val / width ↔ (p.val / width + 2) * width ≤ u.val :=
    Nat.le_div_iff_mul_le hWidth
  have hTail : (p.val / width) * width ≤ n := (Nat.div_mul_le_self p.val width).trans p.isLt.le
  have hU := u.isLt
  rw [hLo]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    by_contra! hf
    have hh := hNeg.mp (by omega : p.val / width + 2 ≤ u.val / width)
    rw [Nat.add_mul] at hh
    have hm := Nat.min_le_left (2 * width) (n - (p.val / width) * width)
    omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    have hlt : u.val < (p.val / width + 2) * width := by
      by_contra! hh
      have hf := hNeg.mpr hh
      omega
    rw [Nat.add_mul] at hlt
    omega

def Slice.input (W : Slice n) (P : Input n) : Input W.count :=
  let coords := Vector.ofFn fun i => P.pt (W.embed i)
  { pt := fun i => coords[i.val]'i.isLt
    distinct := by
      intro a b h
      apply W.embed_injective
      apply P.distinct
      simpa [coords] using h }

@[simp] theorem Slice.input_point (W : Slice n) (P : Input n) (j : Fin W.count) :
    (W.input P).pt j = P.pt (W.embed j) := by simp [Slice.input]

theorem Slice.input_x_injective (W : Slice n) (P : Input n)
    (hx : Function.Injective fun u => (P.pt u).1) : Function.Injective fun j => ((W.input P).pt j).1 := by
  intro i j he
  exact W.embed_injective (hx (by simpa using he))

def mapEdge (f : Fin n → Fin w) (e : Edge n) : Edge w := (f e.1, f e.2)

theorem map_path (f : Fin n → Fin w) {p q : Fin n} {es : List (Edge n)} (h : Path p q es) :
    Path (f p) (f q) (es.map (mapEdge f)) := by
  induction es using List.reverseRecOn generalizing q with
  | nil =>
    obtain rfl := Path.nil_iff.mp h
    exact Path.nil _
  | append_singleton es e ih =>
    obtain ⟨rfl, hp⟩ := Path.snoc_iff.mp h
    simpa [mapEdge] using Path.take (e := mapEdge f e) (ih hp)

theorem feasible_end_mem {P : Input n} {A : Finset (Fin n)} {p q : Fin n} {θ : Threshold}
    {es : List (Edge n)} (h : Feasible P A p θ q es) : q ∈ A := by
  cases es using List.reverseRecOn with
  | nil => exact (Path.nil_iff.mp h.chain.path).symm ▸ h.start_mem
  | append_singleton old e =>
    rw [(Path.snoc_iff.mp h.chain.path).1]
    exact h.destinations e (by simp)

theorem feasible_source_mem {P : Input n} {A : Finset (Fin n)} {p q : Fin n} {θ : Threshold}
    {es : List (Edge n)} (h : Feasible P A p θ q es) {e : Edge n} (he : e ∈ es) : e.1 ∈ A := by
  induction es using List.reverseRecOn generalizing q with
  | nil => simp at he
  | append_singleton old last ih =>
    obtain ⟨rfl, _⟩ := Path.snoc_iff.mp h.chain.path
    obtain ⟨u, v⟩ := last
    have hOld := (Feasible.snoc_iff.mp h).1
    rcases List.mem_append.mp he with he | he
    · exact ih hOld he
    · obtain rfl := List.mem_singleton.mp he
      exact feasible_end_mem hOld

private theorem key_map_of_coords {P : Input n} {Q : Input w} {A : Finset (Fin n)}
    (f : Fin n → Fin w) (hCoords : ∀ u ∈ A, Q.pt (f u) = P.pt u) (e : Edge n)
    (hs : e.1 ∈ A) (ht : e.2 ∈ A) : key Q (mapEdge f e) = key P e := by
  simp [key, mapEdge, Directions.edgeSlope, hCoords _ hs, hCoords _ ht]

theorem map_feasible {P : Input n} {Q : Input w} {A : Finset (Fin n)} {B : Finset (Fin w)}
    {p q : Fin n} {θ : Threshold} {es : List (Edge n)}
    (f : Fin n → Fin w) (hCoords : ∀ u ∈ A, Q.pt (f u) = P.pt u) (hAllowed : ∀ u ∈ A, f u ∈ B)
    (h : Feasible P A p θ q es) : Feasible Q B (f p) θ (f q) (es.map (mapEdge f)) := by
  have hKey (e : Edge n) (he : e ∈ es) : key Q (mapEdge f e) = key P e :=
    key_map_of_coords f hCoords e (feasible_source_mem h he) (h.destinations _ he)
  refine ⟨⟨map_path f h.chain.path, ?_, ?_⟩, hAllowed p h.start_mem, ?_, ?_⟩
  · intro e he
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    have hRight := h.chain.rightward g hg
    change (Q.pt (f g.1)).1 < (Q.pt (f g.2)).1
    rw [hCoords _ (feasible_source_mem h hg), hCoords _ (h.destinations _ hg)]
    exact hRight
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem ?_ h.chain.ordered
    intro e f he hf hlt
    rw [hKey e he, hKey f hf]
    exact hlt
  · intro e he
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    exact hAllowed _ (h.destinations _ hg)
  · intro e he
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    rw [hKey g hg]
    exact h.above g hg

theorem lastSlope_map {P : Input n} {Q : Input w} {A : Finset (Fin n)}
    {p q : Fin n} {θ : Threshold} {es : List (Edge n)}
    (f : Fin n → Fin w) (hCoords : ∀ u ∈ A, Q.pt (f u) = P.pt u)
    (h : Feasible P A p θ q es) : lastSlope Q θ (es.map (mapEdge f)) = lastSlope P θ es := by
  cases es using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e =>
    rw [List.map_append, List.map_singleton, ChainReplacement.lastSlope_snoc, ChainReplacement.lastSlope_snoc]
    exact key_map_of_coords f hCoords e (feasible_source_mem h (by simp)) (h.destinations _ (by simp))

/-- The fast computation runs on `W.count` local points and its chosen
    witness maps back to a minimum for the original window. -/
theorem local_minimum {P : Input n} {W : Slice n} {p q : Fin n} {θ : Threshold} {es : List (Edge n)}
    (hx : Function.Injective fun i => (P.pt i).1) (h : Feasible P W.points p θ q es) :
    let hp := h.start_mem
    let hq := feasible_end_mem h
    ∃ localEdges,
      FastChains.reconstruct (W.input P) Finset.univ (W.project p hp) θ es.length (W.project q hq) = some localEdges ∧
      localEdges.length = es.length ∧ Feasible P W.points p θ q (localEdges.map (mapEdge W.embed)) ∧
      lastSlope P θ (localEdges.map (mapEdge W.embed)) ≤ lastSlope P θ es := by
  let hp := h.start_mem
  let hq := feasible_end_mem h
  let localIndex (u : Fin n) : Fin W.count := if hm : u ∈ W.points then W.project u hm else W.project p hp
  have hCoords (u : Fin n) (hu : u ∈ W.points) : (W.input P).pt (localIndex u) = P.pt u := by
    simp [localIndex, hu]
  have hLocal := map_feasible (B := Finset.univ) localIndex hCoords (fun _ _ => Finset.mem_univ _) h
  obtain ⟨chosen, hChosen, hLen, hFeasible, hMin⟩ := FastChains.reconstruct_minimum (W.input_x_injective P hx) hLocal
  have hUpper (u : Fin W.count) (_ : u ∈ (Finset.univ : Finset (Fin W.count))) :
      P.pt (W.embed u) = (W.input P).pt u := (W.input_point P u).symm
  have hLift := map_feasible W.embed hUpper (fun u _ => W.embed_mem u) hFeasible
  have hSlope := lastSlope_map W.embed hUpper hFeasible
  have hLocalSlope := lastSlope_map localIndex hCoords h
  exact ⟨chosen, by simpa [localIndex, hp, hq] using hChosen, by simpa using hLen,
    by simpa [localIndex, hp, hq] using hLift, by rw [hSlope]; simpa only [hLocalSlope] using hMin⟩

end ConvexLean.StartWindows
