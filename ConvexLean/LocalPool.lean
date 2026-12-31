import ConvexLean.LocalWindows
import ConvexLean.FastPool

/-! One mark's actual window pool. The expensive recurrence runs on the
    materialized slice, and the chosen chains are lifted to global ranks. -/
noncomputable section
namespace ConvexLean.StartWindows

open ChainReplacement (Edge Threshold Feasible lastSlope)
open FastChains (Chosen)
open Cost (Counted)

variable {n : Nat}

private def liftEdges (W : Slice n) : List (Edge W.count) → Counted (List (Edge n))
  | [] => ⟨[], 4⟩
  | e :: es =>
    let rest := liftEdges W es
    ⟨mapEdge W.embed e :: rest.out, rest.steps + 16⟩

private theorem liftEdges_out (W : Slice n) (es : List (Edge W.count)) :
    (liftEdges W es).out = es.map (mapEdge W.embed) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [liftEdges, ih]

private theorem liftEdges_steps (W : Slice n) (es : List (Edge W.count)) :
    (liftEdges W es).steps = 16 * es.length + 4 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [liftEdges, ih, List.length_cons, Nat.mul_succ]

private def liftChoice (W : Slice n) (chosen : Chosen W.count) : Chosen n :=
  ⟨W.embed chosen.endpoint, chosen.edges.map (mapEdge W.embed)⟩

private def liftPool (W : Slice n) : List (Chosen W.count) → Counted (List (Chosen n))
  | [] => ⟨[], 4⟩
  | choice :: choices =>
    let edges := liftEdges W choice.edges
    let rest := liftPool W choices
    ⟨⟨W.embed choice.endpoint, edges.out⟩ :: rest.out, edges.steps + rest.steps + 12⟩

private theorem liftPool_out (W : Slice n) (xs : List (Chosen W.count)) :
    (liftPool W xs).out = xs.map (liftChoice W) := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp [liftPool, liftChoice, liftEdges_out, ih]

private theorem liftPool_steps (W : Slice n) (xs : List (Chosen W.count)) (l : Nat)
    (h : ∀ c ∈ xs, c.edges.length = l) : (liftPool W xs).steps = (16 * l + 16) * xs.length + 4 := by
  induction xs with
  | nil => simp [liftPool]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht : ∀ a ∈ cs, a.edges.length = l := fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [liftPool, liftEdges_steps, hc, ih ht, List.length_cons, Nat.mul_succ]
    omega

private theorem rankSlice_point_mem (width : Nat) (p : Fin n) (hWidth : 0 < width) :
    p ∈ (rankSlice width p).points := by
  rw [rankSlice_points width p hWidth]
  exact mem_window_of_span Fin.val hWidth le_rfl (by omega)

def localPool (P : Input n) (width : Nat) (p : Fin n) (θ : Threshold) (l : Nat)
    (hWidth : 0 < width) : Counted (List (Chosen n)) :=
  let W := rankSlice width p
  let Q := W.input P
  let start := W.project p (rankSlice_point_mem width p hWidth)
  let chosen := FastChains.pool Q Finset.univ start θ l
  let lifted := liftPool W chosen.out
  ⟨lifted.out, chosen.steps + lifted.steps + 24 * W.count + 16⟩

theorem localPool_length (P : Input n) (width : Nat) (p : Fin n) (θ : Threshold) (l : Nat)
    (hWidth : 0 < width) : (localPool P width p θ l hWidth).out.length ≤ (rankSlice width p).count := by
  let W := rankSlice width p
  simp only [localPool, liftPool_out, List.length_map]
  exact FastChains.pool_length (W.input P) Finset.univ (W.project p (rankSlice_point_mem width p hWidth)) θ l

theorem localPool_sound {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    {width : Nat} {p : Fin n} {θ : Threshold} {l : Nat} (hWidth : 0 < width) {c : Chosen n}
    (h : c ∈ (localPool P width p θ l hWidth).out) :
    c.edges.length = l ∧ Feasible P (window Fin.val width p) p θ c.endpoint c.edges := by
  let W := rankSlice width p
  let Q := W.input P
  let start := W.project p (rankSlice_point_mem width p hWidth)
  let gathered := FastChains.pool Q Finset.univ start θ l
  have hMap : c ∈ gathered.out.map (liftChoice W) := by simpa only [localPool, liftPool_out] using h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hMap
  have hw := (FastChains.pool_mem Q Finset.univ start θ l v).mp hv
  obtain ⟨hlen, hf⟩ := FastChains.reconstruct_sound (W.input_x_injective P hx) hw
  have hCoords (u : Fin W.count) (_ : u ∈ (Finset.univ : Finset (Fin W.count))) :
      P.pt (W.embed u) = Q.pt u := (W.input_point P u).symm
  have hGlobal := map_feasible W.embed hCoords (fun u _ => W.embed_mem u) hf
  refine ⟨by simp [liftChoice, hlen], ?_⟩
  simpa [liftChoice, start, W, rankSlice_points width p hWidth] using hGlobal

theorem localPool_attains {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    {width : Nat} {p q : Fin n} {θ : Threshold} {es : List (Edge n)} (hWidth : 0 < width)
    (hOld : Feasible P (window Fin.val width p) p θ q es) :
    ∃ c ∈ (localPool P width p θ es.length hWidth).out, c.endpoint = q ∧ c.edges.length = es.length ∧
      Feasible P (window Fin.val width p) p θ q c.edges ∧ lastSlope P θ c.edges ≤ lastSlope P θ es := by
  let W := rankSlice width p
  have hEq : W.points = window Fin.val width p := rankSlice_points width p hWidth
  have hf : Feasible P W.points p θ q es := by rw [hEq]; exact hOld
  obtain ⟨chosen, hChosen, hLen, hFeasible, hMin⟩ := local_minimum hx hf
  let c : Chosen W.count := ⟨W.project q (feasible_end_mem hf), chosen⟩
  have hPool : c ∈ (FastChains.pool (W.input P) Finset.univ (W.project p hf.start_mem) θ es.length).out :=
    (FastChains.pool_mem _ _ _ _ _ _).mpr hChosen
  refine ⟨liftChoice W c, ?_, ?_, ?_, ?_, hMin⟩
  · simp only [localPool, liftPool_out]
    exact List.mem_map.mpr ⟨c, hPool, rfl⟩
  · simp [liftChoice, c]
  · simp [liftChoice, c, hLen]
  · simpa only [← hEq, liftChoice, c] using hFeasible

/-- The local input and lifts are charged in addition to all dynamic layers
    and all endpoint reconstructions. -/
theorem localPool_steps {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width : Nat) (p : Fin n) (θ : Threshold) (l : Nat) (hWidth : 0 < width) :
    let w := (rankSlice width p).count
    (localPool P width p θ l hWidth).steps ≤
      (2100 * (w + 1) * ((w + 1).log2 + 1) + 12) * l + (40 * l + 116) * w + 60 := by
  let W := rankSlice width p
  let Q := W.input P
  let start := W.project p (rankSlice_point_mem width p hWidth)
  let gathered := FastChains.pool Q Finset.univ start θ l
  have hLen := FastChains.pool_length Q Finset.univ start θ l
  have hPoolCost := FastChains.pool_steps Q Finset.univ start θ l (W.input_x_injective P hx)
  have hAll (c : Chosen W.count) (hc : c ∈ gathered.out) : c.edges.length = l :=
    (FastChains.reconstruct_sound (W.input_x_injective P hx) ((FastChains.pool_mem Q _ start θ l c).mp hc)).1
  have hLift := liftPool_steps W gathered.out l hAll
  have hSize : gathered.out.length ≤ W.count := hLen
  have hMul := Nat.mul_le_mul_left (16 * l + 16) hSize
  let w := W.count
  let layers := (2100 * (w + 1) * ((w + 1).log2 + 1) + 12) * l
  change gathered.steps ≤ layers + 20 * w + 16 + (24 * (l + 1) + 16) * w + 8 + 16 * w + 16 at hPoolCost
  change gathered.steps + (liftPool W gathered.out).steps + 24 * w + 16 ≤ layers + (40 * l + 116) * w + 60
  rw [hLift]
  calc
    _ ≤ (layers + 20 * w + 16 + (24 * (l + 1) + 16) * w + 8 + 16 * w + 16) +
        ((16 * l + 16) * w + 4) + 24 * w + 16 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hPoolCost (Nat.add_le_add_right hMul 4)) _) _
    _ = _ := by ring

end ConvexLean.StartWindows

namespace ConvexLean.StartWindows

open ChainReplacement (Threshold)
open FastChains (Chosen)
open Cost (Counted)

variable {n : ℕ}

/-- Materialize the same slice and lift its witnesses using a supplied pool. -/
def localPoolWith (width : ℕ) (p : Fin n) (hWidth : 0 < width)
    (engine : (W : Slice n) → Fin W.count → Counted (List (Chosen W.count))) : Counted (List (Chosen n)) :=
  let W := rankSlice width p
  let start := W.project p (rankSlice_point_mem width p hWidth)
  let chosen := engine W start
  let lifted := liftPool W chosen.out
  ⟨lifted.out, chosen.steps + lifted.steps + 24 * W.count + 16⟩

theorem localPoolWith_ref (P : Input n) (width : ℕ) (p : Fin n) (θ : Threshold) (l : ℕ) (hWidth : 0 < width)
    (engine : (W : Slice n) → Fin W.count → Counted (List (Chosen W.count)))
    (hEngine : ∀ W start, let before := FastChains.pool (W.input P) Finset.univ start θ l
      (engine W start).out = before.out ∧ (engine W start).steps ≤ 100000*before.steps) :
    (localPoolWith width p hWidth engine).out = (localPool P width p θ l hWidth).out ∧
      (localPoolWith width p hWidth engine).steps ≤ 100000*(localPool P width p θ l hWidth).steps := by
  let W := rankSlice width p
  let start := W.project p (rankSlice_point_mem width p hWidth)
  let old := FastChains.pool (W.input P) Finset.univ start θ l
  let new := engine W start
  have hOut : new.out = old.out := (hEngine W start).1
  have hSteps : new.steps ≤ 100000*old.steps := (hEngine W start).2
  change (liftPool W new.out).out = (liftPool W old.out).out ∧
    new.steps + (liftPool W new.out).steps + 24*W.count + 16 ≤
      100000*(old.steps + (liftPool W old.out).steps + 24*W.count + 16)
  rw [hOut]
  exact ⟨rfl, by omega⟩

end ConvexLean.StartWindows
