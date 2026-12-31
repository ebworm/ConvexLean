import ConvexLean.PathRepresentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! Join disjoint anchor graphs by emitting the anchor before each local word. -/

namespace ConvexLean.PathRepresentation.AnchorUnion

variable {n : ℕ} {N : Fin n → Type*}

abbrev Vertex (N : Fin n → Type*) := Fin 2 ⊕ Sigma N

def start : Vertex N := .inl 0
def stop : Vertex N := .inl 1
def atVertex (i : Fin n) (u : N i) : Vertex N := .inr ⟨i, u⟩

variable {A : Type*} (D : ∀ i, LabeledDAG (N i) A)

inductive Arc {n : ℕ} {N : Fin n → Type*} {A : Type*} (D : ∀ i, LabeledDAG (N i) A) : Vertex N → Vertex N → Prop
  | enter (i : Fin n) : Arc D start (atVertex i (D i).source)
  | follow (i : Fin n) {u v : N i} : (D i).arc u v → Arc D (atVertex i u) (atVertex i v)
  | exit (i : Fin n) : Arc D (atVertex i (D i).sink) stop

def label (tags : Fin n → A) (eqCode : ∀ i, DecidableEq (N i)) : Vertex N → Option A
  | .inl _ => none
  | .inr ⟨i, u⟩ => @ite (Option A) (u = (D i).source) (eqCode i _ _) (some (tags i)) ((D i).label u)

def rank (B : ℕ) : Vertex N → ℕ
  | .inl i => if i = 0 then 0 else B + 1
  | .inr ⟨i, u⟩ => (D i).rank u + 1

def graph (tags : Fin n → A) (eqCode : ∀ i, DecidableEq (N i)) (B : ℕ) (hB : ∀ i u, (D i).rank u < B) :
    LabeledDAG (Vertex N) A where
  arc := Arc D
  label := label D tags eqCode
  rank := rank D B
  source := start
  sink := stop
  source_ne_sink := fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h)
  source_empty := rfl
  sink_empty := rfl
  advances := by
    intro a b h
    cases h with
    | enter i => simp [rank, start, atVertex]
    | follow i h => exact Nat.add_lt_add_right ((D i).advances h) 1
    | exit i =>
      have h := hB i (D i).sink
      simpa [rank, stop, atVertex] using Nat.add_lt_add_right h 1

private theorem map_walk (i : Fin n) {a b : N i} {xs : List (N i)} (h : Walk (D i).arc a b xs) :
    Walk (Arc D) (atVertex i a) (atVertex i b) (xs.map (atVertex i)) := by
  induction h with
  | nil => exact .nil _
  | cons hArc _ ih => exact .cons (.follow i hArc) ih

private theorem from_branch {i : Fin n} {a : N i} {xs : List (Vertex N)}
    (h : Walk (Arc D) (atVertex i a) stop xs) :
    ∃ inner, xs = inner.map (atVertex i) ++ [stop] ∧ Walk (D i).arc a (D i).sink inner := by
  induction xs generalizing a with
  | nil => cases h
  | cons v vs ih =>
    cases h with
    | cons hArc hTail =>
      cases hArc with
      | follow _ hStep =>
        obtain ⟨inner, rfl, hInner⟩ := ih hTail
        exact ⟨_ :: inner, rfl, .cons hStep hInner⟩
      | exit =>
        cases hTail with
        | nil => exact ⟨[], rfl, .nil _⟩
        | cons hNext _ => cases hNext

private theorem from_source {xs : List (Vertex N)} (h : Walk (Arc D) start stop xs) :
    ∃ i : Fin n, ∃ inner, xs = atVertex i (D i).source :: inner.map (atVertex i) ++ [stop] ∧ (D i).Path inner := by
  cases h with
  | cons hArc hTail =>
    cases hArc with
    | enter i =>
      obtain ⟨inner, rfl, hInner⟩ := from_branch D hTail
      exact ⟨i, inner, rfl, hInner⟩

private theorem read_branch (tags : Fin n → A) (eqCode : ∀ i, DecidableEq (N i)) (B : ℕ) (hB : ∀ i u, (D i).rank u < B)
    (i : Fin n) (xs : List (N i)) (h : ∀ u ∈ xs, u ≠ (D i).source) :
    (graph D tags eqCode B hB).read (atVertex i (D i).source :: xs.map (atVertex i) ++ [stop]) = tags i :: (D i).read xs := by
  have hLabel : (graph D tags eqCode B hB).label (atVertex i (D i).source) = some (tags i) := by simp [graph, label, atVertex]
  change ((atVertex i (D i).source :: _) : List (Vertex N)).filterMap (graph D tags eqCode B hB).label = _
  simp only [List.filterMap_cons, hLabel]
  have hInner : (List.filterMap ((graph D tags eqCode B hB).label ∘ atVertex i) xs) =
      xs.filterMap (D i).label := by
    apply List.filterMap_congr rfl
    intro u hu
    simp [graph, label, atVertex, h u hu]
  change tags i :: ((xs.map (atVertex i) ++ [stop]).filterMap (graph D tags eqCode B hB).label) = _
  rw [List.filterMap_append, List.filterMap_map, hInner]
  simp [graph, label, stop, LabeledDAG.read]

theorem spells (tags : Fin n → A) (eqCode : ∀ i, DecidableEq (N i)) (B : ℕ) (hB : ∀ i u, (D i).rank u < B) (word : List A) :
    (graph D tags eqCode B hB).Spells word ↔ ∃ i vs, word = tags i :: vs ∧ (D i).Spells vs := by
  constructor
  · rintro ⟨xs, hx, hRead⟩
    obtain ⟨i, inner, rfl, hInner⟩ := from_source D hx
    have hn (u : N i) (hu : u ∈ inner) : u ≠ (D i).source := by
      intro he
      subst u
      exact (Nat.lt_irrefl _) (hInner.rank_lt_of_mem (D i).rank (D i).advances hu)
    exact ⟨i, _, hRead.symm.trans (read_branch D tags eqCode B hB i inner hn), inner, hInner, rfl⟩
  · rintro ⟨i, vs, rfl, inner, hInner, hRead⟩
    refine ⟨atVertex i (D i).source :: inner.map (atVertex i) ++ [stop], ?_, ?_⟩
    · exact .cons (Arc.enter i) ((map_walk D i hInner).append (.cons (Arc.exit i) (.nil _)))
    · have hn (u : N i) (hu : u ∈ inner) : u ≠ (D i).source := by
        intro he
        subst u
        exact (Nat.lt_irrefl _) (hInner.rank_lt_of_mem (D i).rank (D i).advances hu)
      rw [read_branch D tags eqCode B hB i inner hn, hRead]

theorem unambiguous_of_route (tags : Fin n → A) (eqCode : ∀ i, DecidableEq (N i)) (B : ℕ) (hB : ∀ i u, (D i).rank u < B)
    (hRoute : ∀ i j x y, (D i).Spells x → (D j).Spells y → tags i :: x = tags j :: y → i = j)
    (hD : ∀ i, (D i).Unambiguous) : (graph D tags eqCode B hB).Unambiguous := by
  intro xs ys hx hy he
  obtain ⟨i, inner, rfl, hI⟩ := from_source D hx
  obtain ⟨j, inner', rfl, hJ⟩ := from_source D hy
  have hNI (u : N i) (hu : u ∈ inner) : u ≠ (D i).source := by
    intro he
    subst u
    exact (Nat.lt_irrefl _) (hI.rank_lt_of_mem (D i).rank (D i).advances hu)
  have hNJ (u : N j) (hu : u ∈ inner') : u ≠ (D j).source := by
    intro he
    subst u
    exact (Nat.lt_irrefl _) (hJ.rank_lt_of_mem (D j).rank (D j).advances hu)
  rw [read_branch D tags eqCode B hB i inner hNI, read_branch D tags eqCode B hB j inner' hNJ] at he
  have hEq := hRoute i j _ _ ⟨inner, hI, rfl⟩ ⟨inner', hJ, rfl⟩ he
  have hRead := (List.cons.inj he).2
  subst j
  rw [hD i _ _ hI hJ hRead]

theorem unambiguous (tags : Fin n → A) (eqCode : ∀ i, DecidableEq (N i)) (B : ℕ) (hB : ∀ i u, (D i).rank u < B)
    (hTags : Function.Injective tags) (hD : ∀ i, (D i).Unambiguous) : (graph D tags eqCode B hB).Unambiguous :=
  unambiguous_of_route D tags eqCode B hB (fun _ _ _ _ _ _ he => hTags (List.cons.inj he).1) hD

open scoped BigOperators Classical in
theorem arc_count [∀ i, Fintype (N i)] :
    (Finset.univ.filter (fun p : Vertex N × Vertex N => Arc D p.1 p.2)).card ≤
      2 * n + ∑ i : Fin n, (Finset.univ.filter (fun p : N i × N i => (D i).arc p.1 p.2)).card := by
  classical
  let entering : Finset (Vertex N × Vertex N) := (Finset.univ : Finset (Fin n)).image fun i =>
    (start, atVertex i (D i).source)
  let leaving : Finset (Vertex N × Vertex N) := (Finset.univ : Finset (Fin n)).image fun i =>
    (atVertex i (D i).sink, stop)
  let branches (i : Fin n) := (Finset.univ.filter (fun p : N i × N i => (D i).arc p.1 p.2)).image
    (fun p => (atVertex i p.1, atVertex i p.2))
  let inner := (Finset.univ : Finset (Fin n)).biUnion branches
  have hCover : (Finset.univ.filter (fun p : Vertex N × Vertex N => Arc D p.1 p.2)) ⊆ entering ∪ leaving ∪ inner := by
    rintro ⟨u, v⟩ huv
    have hArc := (Finset.mem_filter.mp huv).2
    cases hArc with
    | enter i => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | exit i => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | @follow i a b h =>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩⟩)
  have hEnter : entering.card ≤ n := (show entering.card ≤ (Finset.univ : Finset (Fin n)).card from Finset.card_image_le).trans_eq (by simp)
  have hExit : leaving.card ≤ n := (show leaving.card ≤ (Finset.univ : Finset (Fin n)).card from Finset.card_image_le).trans_eq (by simp)
  have hInner : inner.card ≤ ∑ i : Fin n, (Finset.univ.filter (fun p : N i × N i => (D i).arc p.1 p.2)).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_image_le)
  have hBound := (Finset.card_le_card hCover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) hInner))
  omega

section Prefix

variable {V : Type*} (G : LabeledDAG V A) (first : A) [DecidableEq V]

def prefixed (B : ℕ) (hB : ∀ u, G.rank u < B) : LabeledDAG (Vertex (fun _ : Fin 1 => V)) A :=
  graph (fun _ : Fin 1 => G) (fun _ => first) (fun _ => inferInstance) B (fun _ => hB)

theorem prefixed_spells (B : ℕ) (hB : ∀ u, G.rank u < B) (w : List A) :
    (prefixed G first B hB).Spells w ↔ ∃ tail, w = first :: tail ∧ G.Spells tail := by
  rw [prefixed, spells]
  exact ⟨fun ⟨_, tail, hw, hTail⟩ => ⟨tail, hw, hTail⟩,
    fun ⟨tail, hw, hTail⟩ => ⟨0, tail, hw, hTail⟩⟩

theorem prefixed_unambiguous (B : ℕ) (hB : ∀ u, G.rank u < B) (h : G.Unambiguous) :
    (prefixed G first B hB).Unambiguous :=
  unambiguous _ _ _ _ _ (fun _ _ _ => Subsingleton.elim _ _) (fun _ => h)

open scoped Classical in
theorem prefixed_size [Fintype V] (B : ℕ) (hB : ∀ u, G.rank u < B) :
    let W := Vertex (fun _ : Fin 1 => V)
    Fintype.card W + (Finset.univ.filter (fun e : W × W => (prefixed G first B hB).arc e.1 e.2)).card ≤
      4 + (Fintype.card V + (Finset.univ.filter (fun e : V × V => G.arc e.1 e.2)).card) := by
  have h := arc_count (fun _ : Fin 1 => G)
  simp only [Fin.sum_univ_one, Nat.mul_one] at h
  change Fintype.card (Vertex (fun _ : Fin 1 => V)) +
    (Finset.univ.filter (fun e : Vertex (fun _ : Fin 1 => V) × Vertex (fun _ : Fin 1 => V) =>
      Arc (fun _ : Fin 1 => G) e.1 e.2)).card ≤ _
  simp only [Vertex, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fin.sum_univ_one]
  exact (Nat.add_le_add_left h (2 + Fintype.card V)).trans_eq (by omega)

end Prefix

theorem prefixed_iff_graph (tags : Fin n → A) (eqCode : ∀ i, DecidableEq (N i)) (B : ℕ) (hB : ∀ i u, (D i).rank u < B)
    (hTags : Function.Injective tags) (i : Fin n) (w : List A) :
    letI := eqCode i
    (prefixed (D i) (tags i) B (hB i)).Spells w ↔
      (graph D tags eqCode B hB).Spells w ∧ w.head? = some (tags i) := by
  rw [prefixed_spells, spells]
  constructor
  · rintro ⟨vs, rfl, hv⟩
    exact ⟨⟨i, vs, rfl, hv⟩, rfl⟩
  · rintro ⟨⟨j, vs, rfl, hv⟩, he⟩
    have hj := hTags (Option.some.inj he)
    subst j
    exact ⟨vs, rfl, hv⟩

end ConvexLean.PathRepresentation.AnchorUnion
