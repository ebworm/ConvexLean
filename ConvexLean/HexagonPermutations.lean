import ConvexLean.HexagonIndices
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! Appendix B.1. The six-group feasibility inequalities are hypotheses.
The paths for different tight sets may use different orders. -/

namespace ConvexLean.PathRepresentation.Hexagons

variable {N : Type*}

abbrev GroupOrder := Equiv.Perm (Fin 6)

def orderedWord (order : GroupOrder) (indices : Fin 6 → Nat) : List Letter :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).map fun i => (order i, indices (order i))

def orderedTight (order : GroupOrder) (x : Triple) : List Letter :=
  orderedWord order (indexAt x)

/-- The geometry rules out every order of a tuple with a violated
inequality. The purely combinatorial argument only needs this direction. -/
def PermutationSound (D : LabeledDAG N Letter) : Prop :=
  ∀ order indices, D.Spells (orderedWord order indices) →
    indices 0 + indices 1 ≤ indices 3 ∧
    indices 1 + indices 2 ≤ indices 4 ∧
    indices 2 + indices 0 ≤ indices 5

/-- Every tight tuple has an accepting path in at least one order. -/
def PermutationComplete (D : LabeledDAG N Letter) (m : Nat) : Prop :=
  ∀ i j k : Fin m, ∃ order, D.Spells (orderedTight order (i, j, k))

private def leftThree (order : GroupOrder) : Finset (Fin 6) :=
  ([0, 1, 2] : List (Fin 6)).toFinset.image order

private def rightThree (order : GroupOrder) : Finset (Fin 6) :=
  ([3, 4, 5] : List (Fin 6)).toFinset.image order

private def fourth (order : GroupOrder) : Bool := decide (exceptional (leftThree order))

private def beforePositions : Bool → List (Fin 6)
  | true => [0, 1, 2]
  | false => [0, 1]

private def afterPositions : Bool → List (Fin 6)
  | true => [4, 5]
  | false => [3, 4, 5]

private def pivotPosition : Bool → Fin 6
  | true => 3
  | false => 2

private def prefixGroups (order : GroupOrder) : Finset (Fin 6) :=
  ((beforePositions (fourth order) ++ [pivotPosition (fourth order)]).toFinset).image order

private def suffixGroups (order : GroupOrder) : Finset (Fin 6) :=
  ((pivotPosition (fourth order) :: afterPositions (fourth order)).toFinset).image order

private def markedGroup (order : GroupOrder) : Fin 6 := order (pivotPosition (fourth order))

private def pre (order : GroupOrder) (x : Triple) : List Letter :=
  (beforePositions (fourth order)).map fun i => (order i, indexAt x (order i))

private def post (order : GroupOrder) (x : Triple) : List Letter :=
  (afterPositions (fourth order)).map fun i => (order i, indexAt x (order i))

private theorem split_word (order : GroupOrder) (indices : Fin 6 → Nat) :
    orderedWord order indices =
      ((beforePositions (fourth order)).map fun i => (order i, indices (order i))) ++
        (markedGroup order, indices (markedGroup order)) ::
        ((afterPositions (fourth order)).map fun i => (order i, indices (order i))) := by
  unfold orderedWord markedGroup
  cases fourth order <;> rfl

private theorem left_right_disjoint (order : GroupOrder) :
    Disjoint (leftThree order) (rightThree order) := by
  apply Finset.disjoint_left.mpr
  intro g hl hr
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hr
  obtain rfl := order.injective hij
  exact Finset.disjoint_left.mp
    (show Disjoint ([0, 1, 2] : List (Fin 6)).toFinset ([3, 4, 5] : List (Fin 6)).toFinset by decide)
    hi hj

private theorem prefix_determines (order : GroupOrder) : determines (prefixGroups order) := by
  by_cases he : exceptional (leftThree order)
  · have hr : fourth order = true := by simp [fourth, he]
    have hf : (prefixGroups order).card = 4 := by
      rw [prefixGroups, hr, Finset.card_image_of_injective _ order.injective]
      decide
    exact determines_four _ hf.ge
  · have hr : fourth order = false := by simp [fourth, he]
    have hs : prefixGroups order = leftThree order := by rw [prefixGroups, hr]; rfl
    rw [hs]
    apply determines_three _ _ he
    rw [leftThree, Finset.card_image_of_injective _ order.injective]
    decide

private theorem suffix_determines (order : GroupOrder) : determines (suffixGroups order) := by
  by_cases he : exceptional (leftThree order)
  · have hr : fourth order = true := by simp [fourth, he]
    have hs : suffixGroups order = rightThree order := by rw [suffixGroups, hr]; rfl
    rw [hs]
    refine determines_three _ ?_ (fun ex => exceptional_intersect _ _ he ex (left_right_disjoint _))
    rw [rightThree, Finset.card_image_of_injective _ order.injective]
    decide
  · have hr : fourth order = false := by simp [fourth, he]
    have hf : (suffixGroups order).card = 4 := by
      rw [suffixGroups, hr, Finset.card_image_of_injective _ order.injective]
      decide
    exact determines_four _ hf.ge

private theorem pre_mem_prefix (order : GroupOrder) {i : Fin 6}
    (hi : i ∈ beforePositions (fourth order)) : order i ∈ prefixGroups order :=
  Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr (List.mem_append_left _ hi), rfl⟩

private theorem pivot_mem_prefix (order : GroupOrder) : markedGroup order ∈ prefixGroups order :=
  Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩

private theorem suffix_not_prefix : ∀ (b : Bool) (i : Fin 6), i ∈ afterPositions b →
    i ∉ (beforePositions b ++ [pivotPosition b]).toFinset := by decide

private theorem post_outside_prefix (order : GroupOrder) {i : Fin 6}
    (hi : i ∈ afterPositions (fourth order)) : order i ∉ prefixGroups order := by
  intro hm
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hm
  obtain rfl := order.injective hj'
  exact suffix_not_prefix _ _ hi hj

private def mix (order : GroupOrder) (x y : Triple) (group : Fin 6) : Nat :=
  if group ∈ prefixGroups order then indexAt x group else indexAt y group

private theorem mix_word (order : GroupOrder) (x y : Triple) :
    orderedWord order (mix order x y) =
      pre order x ++ (markedGroup order, indexAt x (markedGroup order)) :: post order y := by
  rw [split_word]
  have hbefore :
      ((beforePositions (fourth order)).map fun i => (order i, mix order x y (order i))) = pre order x := by
    unfold pre
    apply List.map_congr_left
    intro i hi
    simp [mix, pre_mem_prefix order hi]
  have hafter :
      ((afterPositions (fourth order)).map fun i => (order i, mix order x y (order i))) = post order y := by
    unfold post
    apply List.map_congr_left
    intro i hi
    simp [mix, post_outside_prefix order hi]
  rw [hbefore, hafter]
  simp only [mix, pivot_mem_prefix, ite_true]

private theorem mix_redistributes (order : GroupOrder) (x y : Triple) (g : Fin 6) :
    mix order x y g + mix order y x g = indexAt x g + indexAt y g := by
  by_cases h : g ∈ prefixGroups order <;> simp [mix, h, Nat.add_comm]

private theorem mix_agrees_on_suffix (order : GroupOrder) (x y : Triple)
    (hp : indexAt x (markedGroup order) = indexAt y (markedGroup order)) :
    ∀ g ∈ suffixGroups order, mix order x y g = indexAt y g := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
  rcases List.mem_cons.mp (List.mem_toFinset.mp hi) with rfl | hi
  · change mix order x y (markedGroup order) = indexAt y (markedGroup order)
    simp [mix, pivot_mem_prefix, hp]
  · simp [mix, post_outside_prefix order hi]

private theorem same_marked_node (D : LabeledDAG N Letter) (hSound : PermutationSound D)
    (order : GroupOrder) (x y : Triple) (node : N)
    {preX preY postX postY : List N}
    (hlx : D.label node = some (markedGroup order, indexAt x (markedGroup order)))
    (hly : D.label node = some (markedGroup order, indexAt y (markedGroup order)))
    (hx1 : Walk D.arc D.source node (preX ++ [node])) (hy1 : Walk D.arc D.source node (preY ++ [node]))
    (hx2 : Walk D.arc node D.sink postX) (hy2 : Walk D.arc node D.sink postY)
    (hxp : D.read preX = pre order x) (hyp : D.read preY = pre order y)
    (hxs : D.read postX = post order x) (hys : D.read postY = post order y) : x = y := by
  have hxy : indexAt x (markedGroup order) = indexAt y (markedGroup order) :=
    congrArg Prod.snd (Option.some.inj (hlx.symm.trans hly))
  obtain ⟨hMixedX, hMixedY⟩ := D.splice hlx hx1 hy1 hx2 hy2
  rw [hxp, hys, ← mix_word] at hMixedX
  rw [hyp, hxs, hxy, ← mix_word] at hMixedY
  have ht := splice_tight x y _ _ (mix_redistributes order x y)
    (hSound _ _ hMixedX) (hSound _ _ hMixedY)
  let z : Triple := (mix order x y 0, mix order x y 1, mix order x y 2)
  have hzx : z = x := prefix_determines order z x (by
    intro g hg
    rw [ht g]
    simp [mix, hg])
  have hzy : z = y := suffix_determines order z y (by
    intro g hg
    rw [ht g]
    exact mix_agrees_on_suffix order x y hxy g hg)
  exact hzx.symm.trans hzy

/-- The count concerns labeled nodes, excluding silent source, sink,
and auxiliary nodes. Every tight input injects into an order and such a node. -/
theorem permutation_tight_count {J : Type*} [Fintype N] [Fintype J] (D : LabeledDAG N Letter)
    (hSound : PermutationSound D) (index : J → Triple) (hi : Function.Injective index)
    (hComplete : ∀ x, ∃ order, D.Spells (orderedTight order (index x))) :
    Fintype.card J ≤ 720 * Fintype.card {v : N // (D.label v).isSome} := by
  classical
  choose order ho using hComplete
  have hsplit (x : J) :=
    D.spell_split (pre := pre (order x) (index x)) (post := post (order x) (index x))
      (a := (markedGroup (order x), indexAt (index x) (markedGroup (order x)))) (by
        have hx := ho x
        rw [orderedTight, split_word] at hx
        exact hx)
  choose node ys zs hLabel hPre hPost hReadPre hReadPost using hsplit
  let marked (x : J) : GroupOrder × {v : N // (D.label v).isSome} :=
    (order x, ⟨node x, by simp [hLabel x]⟩)
  have hMarked : Function.Injective marked := by
    intro x y he
    have hOrder : order x = order y := congrArg Prod.fst he
    have hNode : node x = node y := congrArg (fun z => z.2.val) he
    have hyLabel := hLabel y
    have hyPre := hPre y
    have hyPost := hPost y
    have hyReadPre := hReadPre y
    have hyReadPost := hReadPost y
    rw [← hOrder, ← hNode] at hyLabel
    rw [← hNode] at hyPre hyPost
    rw [← hOrder] at hyReadPre hyReadPost
    exact hi (same_marked_node D hSound (order x) (index x) (index y) (node x)
      (hLabel x) hyLabel (hPre x) hyPre (hPost x) hyPost
      (hReadPre x) hyReadPre (hReadPost x) hyReadPost)
  have hc := Fintype.card_le_of_injective marked hMarked
  have hOrderCard : Fintype.card GroupOrder = 720 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  simpa only [Fintype.card_prod, hOrderCard] using hc

theorem permutation_lower_bound [Fintype N] (D : LabeledDAG N Letter) (m : Nat)
    (hSound : PermutationSound D) (hComplete : PermutationComplete D m) :
    m ^ 3 ≤ 720 * Fintype.card {v : N // (D.label v).isSome} := by
  let index (x : Fin m × Fin m × Fin m) : Triple := (x.1, x.2.1, x.2.2)
  have hi : Function.Injective index := by
    intro x y he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he))
      (Prod.ext (Fin.ext (congrArg (fun z => z.2.1) he)) (Fin.ext (congrArg (fun z => z.2.2) he)))
  have hc := permutation_tight_count D hSound index hi (fun x => hComplete x.1 x.2.1 x.2.2)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
    Nat.mul_assoc] using hc

theorem permutation_point_count_lower_bound [Fintype N] (D : LabeledDAG N Letter)
    (m points padding : Nat) (hm : 0 < m) (hSize : points ≤ 9 * m + padding)
    (hSound : PermutationSound D) (hComplete : PermutationComplete D m) :
    points ^ 3 ≤ (720 * (9 + padding) ^ 3) * Fintype.card {v : N // (D.label v).isSome} := by
  have hp : points ≤ (9 + padding) * m := by
    rw [Nat.add_mul]
    exact hSize.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _)
  calc
    _ ≤ ((9 + padding) * m) ^ 3 := Nat.pow_le_pow_left hp 3
    _ = (9 + padding) ^ 3 * (m ^ 3) := by ring
    _ ≤ (9 + padding) ^ 3 * (720 * Fintype.card {v : N // (D.label v).isSome}) :=
      Nat.mul_le_mul_left _ (permutation_lower_bound D m hSound hComplete)
    _ = _ := by ring

end ConvexLean.PathRepresentation.Hexagons
