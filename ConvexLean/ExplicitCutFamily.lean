import ConvexLean.ExplicitCrossing
import ConvexLean.TerrainCutSpace

/-! Assemble the six dense rows per cut from an explicit ordered edge list. -/
namespace ConvexLean.DyadicCuts.ExplicitCrossing

open Cost (Counted)
open OrderedGraph CutSchedule
open scoped BigOperators

def Complete {n : ℕ} (G : OrderedGraph (Fin n)) (es : List (Edge n)) : Prop :=
  ∀ a b, (a,b) ∈ es ↔ G.edge a b

private theorem cut_top {H : ℕ} (i : CutIndex H) : base i+side i+side i ≤ 2^H := by
  have hHeight := Nat.succ_le_of_lt i.1.isLt
  have he : base i+side i+side i = (i.2.val+1)*2^(i.1.val+1) := by
    simp only [base,side,Nat.pow_succ]
    ring
  rw [he]
  calc
    _ ≤ 2^(H-(i.1.val+1))*2^(i.1.val+1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.2.isLt)
    _ = _ := by rw [← Nat.pow_add,Nat.sub_add_cancel hHeight]

private theorem level_iff {n H : ℕ} (hPad : n ≤ 2^H) {a b : Fin n} (hab : a < b) (i : CutIndex H)
    (hShared : a ∈ (cut i).left ∨ b ∈ (cut i).right) :
    level (SparseCutAdjacency.logarithms (2^H)).out (a,b) = i.1.val ↔
      a ∈ (cut i).left ∧ b ∈ (cut i).right := by
  have hd : a.val ^^^ b.val < 2^H := Nat.xor_lt_two_pow (a.isLt.trans_le hPad) (b.isLt.trans_le hPad)
  rw [level, SparseCutAdjacency.logarithms_get hd]
  obtain ⟨hk,hj,ha,hb⟩ := SparseCutAdjacency.xor_cut hPad hab
  let j : CutIndex H := ⟨⟨(a.val ^^^ b.val).log2,hk⟩,⟨a.val / 2^((a.val ^^^ b.val).log2+1),hj⟩⟩
  change j.1.val = i.1.val ↔ _
  have hA : a ∈ (cut j).left := ha
  have hB : b ∈ (cut j).right := hb
  constructor
  · intro hSame
    have hIndex : j.2.val = i.2.val := by
      rcases hShared with hs | hs
      · have hl := (left_iff j a).mp hA
        have hl' := (congrArg (fun k : ℕ => a.val / 2^k) hSame).symm.trans hl
        have hr := (left_iff i a).mp hs
        omega
      · have hl := (right_iff j b).mp hB
        have hl' := (congrArg (fun k : ℕ => b.val / 2^k) hSame).symm.trans hl
        have hr := (right_iff i b).mp hs
        omega
    exact ⟨(left_iff i a).mpr (by simpa only [hSame,hIndex] using (left_iff j a).mp hA),
      (right_iff i b).mpr (by simpa only [hSame,hIndex] using (right_iff j b).mp hB)⟩
  · intro hI
    obtain ⟨z,_,hOnly⟩ := separates_uniquely hPad hab
    have he : j = i := (hOnly j ⟨hA,hB⟩).trans (hOnly i hI).symm
    exact congrArg (fun k : CutIndex H => k.1.val) he

private theorem first_candidates {n H : ℕ} (hPad : n ≤ 2^H) {G : OrderedGraph (Fin n)}
    {es : List (Edge n)} (hList : Complete G es) (i : CutIndex H) {x t : ℕ} (hx : x < side i) :
    candidates (SparseCutAdjacency.logarithms (2^H)).out es i.1.val (base i+x) t ↔
      t ∈ (Offset.cut (base i) (side i)).right ∧ G.padNat.edge (base i+x) t := by
  constructor
  · rintro ⟨⟨a,b⟩,he,hk,ha,hb⟩
    have hEdge : G.edge a b := (hList a b).mp he
    have hA : a ∈ (cut i).left := (padded_left_iff i a).mp (ha.symm ▸ Offset.left_mem.mpr hx)
    have hB := ((level_iff hPad (G.edge_lt hEdge) i (.inl hA)).mp hk).2
    rw [← ha, ← hb]
    exact ⟨(padded_right_iff i b).mpr hB, (G.padNat_edge).mpr hEdge⟩
  · rintro ⟨hT,ha,hb,he⟩
    let a : Fin n := ⟨base i+x,ha⟩
    let b : Fin n := ⟨t,hb⟩
    have hA := (padded_left_iff i a).mp (Offset.left_mem.mpr hx)
    have hB := (padded_right_iff i b).mp hT
    exact ⟨(a,b),(hList a b).mpr he,(level_iff hPad (G.edge_lt he) i (.inl hA)).mpr ⟨hA,hB⟩,rfl,rfl⟩

private theorem last_candidates {n H : ℕ} (hPad : n ≤ 2^H) {G : OrderedGraph (Fin n)}
    {es : List (Edge n)} (hList : Complete G es) (i : CutIndex H) {y t : ℕ} (hy : y < side i) :
    candidates (SparseCutAdjacency.logarithms (2^H)).out es i.1.val t (base i+side i+y) ↔
      t ∈ (Offset.cut (base i) (side i)).left ∧ G.padNat.edge t (base i+side i+y) := by
  constructor
  · rintro ⟨⟨a,b⟩,he,hk,ha,hb⟩
    have hEdge : G.edge a b := (hList a b).mp he
    have hB : b ∈ (cut i).right := (padded_right_iff i b).mp (hb.symm ▸ Offset.right_mem.mpr hy)
    have hA := ((level_iff hPad (G.edge_lt hEdge) i (.inr hB)).mp hk).1
    rw [← ha, ← hb]
    exact ⟨(padded_left_iff i a).mpr hA, (G.padNat_edge).mpr hEdge⟩
  · rintro ⟨hT,ha,hb,he⟩
    let a : Fin n := ⟨t,ha⟩
    let b : Fin n := ⟨base i+side i+y,hb⟩
    have hA := (padded_left_iff i a).mp hT
    have hB := (padded_right_iff i b).mp (Offset.right_mem.mpr hy)
    exact ⟨(a,b),(hList a b).mpr he,(level_iff hPad (G.edge_lt he) i (.inr hB)).mpr ⟨hA,hB⟩,rfl,rfl⟩

private theorem Best.map {α β : Type} [LinearOrder α] [LinearOrder β] {p : α → Prop} {s : Option α}
    (h : Best p s) (f : α → β) (hf : Monotone f) :
    Best (fun y => ∃ x, p x ∧ f x = y) (s.map f) := by
  cases s with
  | none => rintro y ⟨x,hx,_⟩; exact h x hx
  | some a =>
    refine ⟨⟨a,h.1,rfl⟩,?_⟩
    rintro y ⟨x,hx,rfl⟩
    exact hf (h.2 x hx)

def read {H : ℕ} (T : Table) (i : CutIndex H) : Counted Arrays :=
  let width := 1 <<< H
  let s := 1 <<< i.1.val
  let b := i.2.val <<< (i.1.val+1)
  let first := Array.ofFn fun x : Fin s =>
    (T.first.getD (key width i.1.val (b+x.val)) none).map (·-(b+s))
  let last := Array.ofFn fun y : Fin s =>
    (T.last.getD (key width i.1.val (b+s+y.val)) none).map (fun x => OrderDual.ofDual x-b)
  ⟨⟨s,first,last,#[],#[],#[],#[]⟩,36*s+32⟩

theorem read_side {H : ℕ} (T : Table) (i : CutIndex H) : (read T i).out.side = side i :=
  (SparseCutAdjacency.side_shift i).symm

theorem read_lastSize {H : ℕ} (T : Table) (i : CutIndex H) :
    (read T i).out.lastAcross.size = (read T i).out.side := by simp [read]

theorem read_steps {H : ℕ} (T : Table) (i : CutIndex H) : (read T i).steps = 36*side i+32 := by
  simp [read, SparseCutAdjacency.side_shift i]

private theorem read_first {H : ℕ} (T : Table) (i : CutIndex H) {x : ℕ} (hx : x < side i) :
    (read T i).out.f x =
      (T.first.getD (key (2^H) i.1.val (base i+x)) none).map (·-(base i+side i)) := by
  unfold read Arrays.f
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  rw [← Array.getElem_eq_getD (h := by simpa [side,Nat.shiftLeft_eq] using hx), Array.getElem_ofFn]
  have hb := SparseCutAdjacency.base_shift i
  rw [Nat.shiftLeft_eq] at hb
  simp only [side, hb]

private theorem read_last {H : ℕ} (T : Table) (i : CutIndex H) {y : ℕ} (hy : y < side i) :
    (read T i).out.g y =
      (T.last.getD (key (2^H) i.1.val (base i+side i+y)) none).map (fun x => OrderDual.ofDual x-base i) := by
  unfold read Arrays.g
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  rw [← Array.getElem_eq_getD (h := by simpa [side,Nat.shiftLeft_eq] using hy), Array.getElem_ofFn]
  have hb := SparseCutAdjacency.base_shift i
  rw [Nat.shiftLeft_eq] at hb
  simp only [side, hb]

private theorem first_best {n H : ℕ} (hPad : n ≤ 2^H) {G : OrderedGraph (Fin n)}
    {es : List (Edge n)} (hList : Complete G es) (i : CutIndex H) {x : ℕ} (hx : x < side i) :
    Best (fun y => y < side i ∧ G.padNat.edge (base i+x) (base i+side i+y)) ((read (fill H es).out i).out.f x) := by
  have hTop := cut_top i
  have hT := (fill_valid hPad es).first i.1.val (base i+x) i.1.isLt (by omega)
  rw [read_first _ i hx]
  apply (hT.map (·-(base i+side i)) (fun _ _ he => Nat.sub_le_sub_right he _)).congr
  intro y
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hm,he⟩ := (first_candidates hPad hList i hx).mp ht
    obtain ⟨z,hz,rfl⟩ := Offset.right_coord hm
    simpa using show z < side i ∧ G.padNat.edge (base i+x) (base i+side i+z) from ⟨hz,he⟩
  · rintro ⟨hy,he⟩
    exact ⟨base i+side i+y,(first_candidates hPad hList i hx).mpr ⟨Offset.right_mem.mpr hy,he⟩,
      by omega⟩

private theorem last_best {n H : ℕ} (hPad : n ≤ 2^H) {G : OrderedGraph (Fin n)}
    {es : List (Edge n)} (hList : Complete G es) (i : CutIndex H) {y : ℕ} (hy : y < side i) :
    Best (fun x : ℕᵒᵈ =>
      OrderDual.ofDual x < side i ∧ G.padNat.edge (base i+OrderDual.ofDual x) (base i+side i+y))
      ((read (fill H es).out i).out.g y) := by
  have hTop := cut_top i
  have hT := (fill_valid hPad es).last i.1.val (base i+side i+y) i.1.isLt (by omega)
  rw [read_last _ i hy]
  have hMono : Monotone (fun x : ℕᵒᵈ => OrderDual.toDual (OrderDual.ofDual x-base i)) := by
    intro a b h
    exact Nat.sub_le_sub_right h _
  apply (hT.map _ hMono).congr
  intro x
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hm,he⟩ := (last_candidates hPad hList i hy).mp ht
    obtain ⟨z,hz,heZ⟩ := Offset.left_coord hm
    have heZ' : t = OrderDual.toDual (base i+z) := heZ
    subst t
    simpa using show z < side i ∧ G.padNat.edge (base i+z) (base i+side i+y) from ⟨hz,he⟩
  · rintro ⟨hx,he⟩
    refine ⟨OrderDual.toDual (base i+OrderDual.ofDual x),
      (last_candidates hPad hList i hy).mpr ⟨Offset.left_mem.mpr hx,he⟩,?_⟩
    change base i+OrderDual.ofDual x-base i = OrderDual.ofDual x
    omega

theorem read_models {n H : ℕ} (hPad : n ≤ 2^H) {G : OrderedGraph (Fin n)}
    {es : List (Edge n)} (hList : Complete G es) (i : CutIndex H) :
    Inside.Crossing G.padNat (base i) (read (fill H es).out i).out := by
  have hSide := read_side (fill H es).out i
  refine ⟨?_,?_,?_,?_⟩
  · intro x y hx hy
    have hx' : x < side i := hSide ▸ hx
    have hy' : y < side i := hSide ▸ hy
    have h := (first_best hPad hList i hx').some_iff (y := y)
    rw [hSide,h]
    constructor
    · rintro ⟨⟨_,he⟩,hMin⟩
      have hMem := G.padNat.mem_rightNeighbors.mpr ⟨Offset.right_mem.mpr hy',he⟩
      apply le_antisymm (Finset.min_le hMem)
      apply Finset.le_min
      intro t ht
      obtain ⟨hm,hEdge⟩ := G.padNat.mem_rightNeighbors.mp ht
      obtain ⟨z,hz,rfl⟩ := Offset.right_coord hm
      exact WithTop.coe_le_coe.mpr (Nat.add_le_add_left (hMin z ⟨hz,hEdge⟩) _)
    · intro hMin
      have hMem := G.padNat.firstAcross_mem hMin
      refine ⟨⟨hy',hMem.2⟩,?_⟩
      rintro z ⟨hz,hEdge⟩
      have hep := G.padNat.firstAcross_le (Offset.right_mem.mpr hz) hEdge
      rw [hMin,WithTop.coe_le_coe] at hep
      omega
  · intro x y hx hy
    have hx' : x < side i := hSide ▸ hx
    have hy' : y < side i := hSide ▸ hy
    have h : (read (fill H es).out i).out.g y = some x ↔
        (x < side i ∧ G.padNat.edge (base i+x) (base i+side i+y)) ∧
          ∀ z : ℕ, z < side i ∧ G.padNat.edge (base i+z) (base i+side i+y) → z ≤ x :=
      Best.some_iff (α := ℕᵒᵈ) (last_best hPad hList i hy') (y := OrderDual.toDual x)
    rw [hSide,h]
    constructor
    · rintro ⟨⟨_,he⟩,hMax⟩
      have hMem := G.padNat.mem_leftNeighbors.mpr ⟨Offset.left_mem.mpr hx',he⟩
      apply le_antisymm _ (Finset.le_max hMem)
      apply Finset.max_le
      intro t ht
      obtain ⟨hm,hEdge⟩ := G.padNat.mem_leftNeighbors.mp ht
      obtain ⟨z,hz,rfl⟩ := Offset.left_coord hm
      have hLe : z ≤ x := hMax z ⟨hz,hEdge⟩
      exact WithBot.coe_le_coe.mpr (Nat.add_le_add_left hLe _)
    · intro hMax
      have hMem := G.padNat.lastAcross_mem hMax
      refine ⟨⟨hx',hMem.2⟩,?_⟩
      rintro z ⟨hz,hEdge⟩
      have hep := G.padNat.le_lastAcross (Offset.left_mem.mpr hz) hEdge
      rw [hMax,WithBot.coe_le_coe] at hep
      omega
  · intro x y hx he
    have hx' : x < side i := hSide ▸ hx
    exact hSide.symm ▸ ((first_best hPad hList i hx').some_iff.mp he).1.1
  · intro x y hy he
    have hy' : y < side i := hSide ▸ hy
    exact hSide.symm ▸ ((last_best hPad hList i hy').some_iff.mp he).1.1

private theorem read_firstSize {H : ℕ} (T : Table) (i : CutIndex H) :
    (read T i).out.firstAcross.size = (read T i).out.side := by simp [read]

noncomputable def hierarchy {n : ℕ} (H : ℕ) (es : List (Edge n)) : Counted Hierarchy.Prepared :=
  let sweep := fill H es
  let tree := buildCrossing (read sweep.out) H le_rfl (rootBlock H)
  ⟨tree.out.cuts, sweep.steps+tree.steps+8⟩

theorem hierarchy_certified {n H : ℕ} (hPad : n ≤ 2^H) {G : OrderedGraph (Fin n)} (hX : G.Capped)
    {es : List (Edge n)} (hList : Complete G es) :
    Hierarchy.Certified G.padNat 0 H (hierarchy H es).out ∧ BoundedTree (hierarchy H es).out := by
  have h := (buildCrossing_certified hX (read (fill H es).out) (read_side _)
    (read_lastSize _) (read_models hPad hList) H le_rfl (rootBlock H)).2
  simpa only [hierarchy,rootBlock,Nat.zero_mul] using h

noncomputable def prepare {n : ℕ} (H : ℕ) {G : OrderedGraph (Fin n)} (hX : G.Capped)
    (hPad : n ≤ 2^H) (es : List (Edge n)) (hList : Complete G es) : Counted (CutFamily G H) :=
  let built := hierarchy H es
  let flat := Hierarchy.flatten H built.out
  let spec := Hierarchy.flatCutFamily (hierarchy_certified hPad hX hList).1
  ⟨⟨Hierarchy.flatAt flat.out,spec.side_eq,spec.models⟩,built.steps+flat.steps+8⟩

theorem prepare_bounded {n H : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped)
    (hPad : n ≤ 2^H) (es : List (Edge n)) (hList : Complete G es) (i : CutIndex H) :
    CutValuesBounded ((prepare H hX hPad es hList).out.arrays i) := by
  have h := hierarchy_certified hPad hX hList
  obtain ⟨A,hA,_,_⟩ := h.1.lookup i.1.isLt i.2.isLt
  change CutValuesBounded (Hierarchy.flatAt (Hierarchy.flatten H (hierarchy H es).out).out i)
  rw [Hierarchy.flatten_at,hA,Option.getD_some]
  exact bounded_lookup h.2 H i.1.val i.2.val hA

theorem prepare_steps {n H : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped)
    (hPad : n ≤ 2^H) (es : List (Edge n)) (hList : Complete G es) :
    (prepare H hX hPad es hList).steps ≤ 64*es.length+440*((H+1)*2^H) := by
  classical
  let sweep := fill H es
  let tree := buildCrossing (read sweep.out) H le_rfl (rootBlock H)
  let cap := (H+1)*2^H
  have hTree := buildCrossing_steps (read sweep.out) (read_side _) H le_rfl (rootBlock H)
  rw [← List.sum_toFinset _ (subtreeCuts_nodup _ _ _),subtreeCuts_root_entries] at hTree
  have hRead : (∑ i : CutIndex H, (read sweep.out i).steps) ≤ 68*(H*2^H) := by
    calc
      _ ≤ ∑ i : CutIndex H, 68*side i := Finset.sum_le_sum fun i _ => by
        rw [read_steps]
        have hs : 0 < side i := Nat.pow_pos (by decide)
        omega
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (VisibleHierarchyCosts.cutList_side_budget H)
  have hSum : H*2^H ≤ cap := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hTree' : tree.steps ≤ 328*cap := by
    change tree.steps ≤ _ at hTree
    rw [show 260*2^H*(H+1) = 260*cap by dsimp [cap]; ring] at hTree
    omega
  have hFill : sweep.steps ≤ 64*es.length+20*cap+24 := by
    rw [show sweep.steps = _ from fill_steps H es]
    have he : (8*H+12)*2^H ≤ 20*cap := by
      rw [show 20*cap = (20*(H+1))*2^H by dsimp [cap]; rw [Nat.mul_assoc]]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hFlat := Hierarchy.flatten_steps H (hierarchy H es).out
  rw [Nat.mul_assoc] at hFlat
  change (Hierarchy.flatten H (hierarchy H es).out).steps ≤ 48*cap at hFlat
  have hPos : 0 < cap := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  change sweep.steps+tree.steps+8+(Hierarchy.flatten H (hierarchy H es).out).steps+8 ≤ 64*es.length+440*cap
  omega

theorem prepare_steps_input {n : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped)
    (es : List (Edge n)) (hList : Complete G es) :
    (prepare (n.log2+1) hX Nat.lt_log2_self.le es hList).steps ≤
      64*es.length+880*((n+1)*(n.log2+2)) := by
  have h := prepare_steps hX Nat.lt_log2_self.le es hList
  have hPad : 2^(n.log2+1) ≤ 2*(n+1) := by
    cases n with
    | zero => decide
    | succ n =>
       rw [Nat.pow_succ,Nat.mul_comm 2 (n+1+1)]
       exact Nat.mul_le_mul_right _ ((Nat.log2_self_le (Nat.succ_ne_zero n)).trans (Nat.le_succ _))
  exact h.trans (Nat.add_le_add_left
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPad)).trans_eq (by ring)) _)

theorem prepare_width {n H : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped)
    (hPad : n ≤ 2^H) (es : List (Edge n)) (hList : Complete G es) (i : CutIndex H) :
    TerrainCutSpace.HasWidth ((prepare H hX hPad es hList).out.arrays i) := by
  have hS := (TerrainCutSpace.built_sized (read (fill H es).out) (read_side _)
    (fun j => ⟨read_firstSize _ j,read_lastSize _ j⟩) H le_rfl (rootBlock H)).2.2
  obtain ⟨A,hA,_,_⟩ := (hierarchy_certified hPad hX hList).1.lookup i.1.isLt i.2.isLt
  change TerrainCutSpace.HasWidth (Hierarchy.flatAt (Hierarchy.flatten H (hierarchy H es).out).out i)
  rw [Hierarchy.flatten_at,hA,Option.getD_some]
  exact TerrainCutSpace.sized_lookup hS H i.1.val i.2.val hA

theorem prepare_slots {n H : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped)
    (hPad : n ≤ 2^H) (es : List (Edge n)) (hList : Complete G es) :
    (∑ i : CutIndex H, TerrainCutSpace.slots ((prepare H hX hPad es hList).out.arrays i)) ≤
      6*(H*2^H) := by
  have hAt (i : CutIndex H) :
      TerrainCutSpace.slots ((prepare H hX hPad es hList).out.arrays i) = 6*side i := by
    rw [(prepare_width hX hPad es hList i).slots,(prepare H hX hPad es hList).out.side_eq i]
  simp only [hAt,← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (VisibleHierarchyCosts.cutList_side_budget H)

end ConvexLean.DyadicCuts.ExplicitCrossing
