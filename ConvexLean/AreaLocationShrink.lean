import ConvexLean.AreaPointLocation

/-! Combinatorial progress for a low-degree deletion round and the
    corresponding logarithmic number of hierarchy levels. -/
namespace ConvexLean.AreaPointLocation

open scoped BigOperators

def Independent {V : Type*} (neighbors : V → Finset V) (vertices : Finset V) : Prop :=
  ∀ x ∈ vertices, ∀ y ∈ vertices, x ≠ y → y ∉ neighbors x

theorem exists_independent_cover {V : Type*} (neighbors : V → Finset V) (eligible : Finset V)
    (cap : ℕ) (hSym : ∀ x y, y ∈ neighbors x ↔ x ∈ neighbors y)
    (hCap : ∀ x ∈ eligible, (neighbors x).card ≤ cap) :
    ∃ selected ⊆ eligible, Independent neighbors selected ∧ eligible.card ≤ (cap+1)*selected.card := by
  classical
  let choices := eligible.powerset.filter (Independent neighbors)
  have hChoices : choices.Nonempty := ⟨∅,by simp [choices,Independent]⟩
  obtain ⟨selected,hSelected,hMax⟩ := choices.exists_max_image Finset.card hChoices
  obtain ⟨hSub,hIndependent⟩ := Finset.mem_filter.mp hSelected
  have hs : selected ⊆ eligible := Finset.mem_powerset.mp hSub
  let neighborhoods := selected.biUnion fun x => insert x (neighbors x)
  have hCover : eligible ⊆ neighborhoods := by
    intro x hx
    by_contra hMissing
    have hxSelected : x ∉ selected := fun hx' => hMissing
      (Finset.mem_biUnion.mpr ⟨x,hx',Finset.mem_insert_self _ _⟩)
    have hNo (y : V) (hy : y ∈ selected) : x ∉ neighbors y := fun he => hMissing
      (Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_insert_of_mem he⟩)
    have hNew : Independent neighbors (insert x selected) := by
      intro u hu v hv hUV
      rcases Finset.mem_insert.mp hu with heU | hu
      · rcases Finset.mem_insert.mp hv with heV | hv
        · exact (hUV (heU.trans heV.symm)).elim
        · intro he
          exact hNo v hv ((hSym x v).mp (heU ▸ he))
      · rcases Finset.mem_insert.mp hv with heV | hv
        · intro he
          exact hNo u hu (heV ▸ he)
        · exact hIndependent u hu v hv hUV
    have hNewMem : insert x selected ∈ choices :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hs),hNew⟩
    have hContra := hMax _ hNewMem
    rw [Finset.card_insert_of_notMem hxSelected] at hContra
    omega
  refine ⟨selected,hs,hIndependent,(Finset.card_le_card hCover).trans ?_⟩
  unfold neighborhoods
  rw [Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro x hx
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hCap x (hs hx)))

/-- A low-degree independent deletion removes at least one thirty-second
    of the eligible vertex set under the specified mean degree bound.
    The degree sum includes edges to any protected vertices. -/
theorem lowDegree_round {V : Type*} [DecidableEq V] (neighbors : V → Finset V) (vertices : Finset V)
    (hSym : ∀ x y, y ∈ neighbors x ↔ x ∈ neighbors y)
    (hDegree : (∑ x ∈ vertices, (neighbors x).card) ≤ 7*vertices.card) :
    ∃ removed ⊆ vertices, Independent neighbors removed ∧
      (∀ x ∈ removed, (neighbors x).card ≤ 15) ∧
      32*(vertices \ removed).card ≤ 31*vertices.card := by
  classical
  let allowed := vertices.filter fun x => (neighbors x).card ≤ 15
  let high := vertices.filter fun x => ¬ (neighbors x).card ≤ 15
  have hSum : allowed.card+high.card = vertices.card := Finset.card_filter_add_card_filter_not _
  have hHigh : 16*high.card ≤ 7*vertices.card := by
    calc
      _ = ∑ _ ∈ high, 16 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ high, (neighbors x).card := Finset.sum_le_sum fun x hx =>
        Nat.succ_le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ vertices, (neighbors x).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := hDegree
  obtain ⟨removed,hr,hIndependent,hCount⟩ :=
    exists_independent_cover neighbors allowed 15 hSym (fun x hx => (Finset.mem_filter.mp hx).2)
  have hSub : removed ⊆ vertices := hr.trans (Finset.filter_subset _ _)
  refine ⟨removed,hSub,hIndependent,fun x hx => (Finset.mem_filter.mp (hr hx)).2,?_⟩
  have he := Finset.card_sdiff_add_card_eq_card hSub
  omega

theorem Shrinks.power_bound {α : Type*} {ratio : ℕ} {row : Array (Node α)}
    {rest : List (Array (Node α))} (h : Shrinks ratio row rest) :
    (ratio+1)^rest.length*row.size ≤ ratio^rest.length*(finest row rest).size := by
  induction h with
  | bottom => simp [finest]
  | @more row next rest hRound _ ih =>
    simp only [finest,List.length_cons,Nat.pow_succ]
    calc
      _ = (ratio+1)^rest.length*((ratio+1)*row.size) := by ring
      _ ≤ (ratio+1)^rest.length*(ratio*next.size) := Nat.mul_le_mul_left _ hRound
      _ = ((ratio+1)^rest.length*next.size)*ratio := by ring
      _ ≤ (ratio^rest.length*(finest next rest).size)*ratio := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem Shrinks.depth_31 {α : Type*} {a : ℕ} {row : Array (Node α)}
    {rest : List (Array (Node α))} (h : Shrinks 31 row rest)
    (hRoot : 0 < row.size) (hLast : (finest row rest).size ≤ a) :
    rest.length+1 ≤ 32*(a.log2+1) := by
  let d := a.log2+1
  by_contra! hDepth
  have hEnough : 32*d ≤ rest.length := by omega
  let r := rest.length-32*d
  have hEq : rest.length = 32*d+r := by omega
  have hPower := h.power_bound
  change 32^rest.length*row.size ≤ 31^rest.length*(finest row rest).size at hPower
  have hReduced : 32^(32*d) ≤ 31^(32*d)*(finest row rest).size := by
    apply Nat.le_of_mul_le_mul_right (c := 32^r) _ (Nat.pow_pos (by decide))
    calc
      _ = 32^rest.length := by rw [hEq,Nat.pow_add]
      _ ≤ 32^rest.length*row.size := Nat.le_mul_of_pos_right _ hRoot
      _ ≤ _ := hPower
      _ = (31^(32*d)*(finest row rest).size)*31^r := by rw [hEq,Nat.pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have hDouble : 2^d*31^(32*d) ≤ 32^(32*d) := by
    have hBlock : 2*31^32 ≤ (32 : ℕ)^32 := by decide
    have hh := Nat.pow_le_pow_left hBlock d
    rw [Nat.mul_pow] at hh
    simpa only [Nat.pow_mul] using hh
  have hFinal : 2^d ≤ (finest row rest).size := by
    apply Nat.le_of_mul_le_mul_right (c := 31^(32*d)) _ (Nat.pow_pos (by decide))
    exact (hDouble.trans hReduced).trans_eq (Nat.mul_comm ..)
  exact (Nat.not_le_of_lt (Nat.lt_log2_self (n := a))) (hFinal.trans hLast)

theorem QueryBounds.of_shrinks_31 {α : Type*} (T : Hierarchy α) {a fan : ℕ}
    (hRoot : 0 < T.root.size) (hRoots : T.root.size ≤ fan)
    (hChild : BoundedChildren fan (T.root :: T.rest))
    (hShrink : Shrinks 31 T.root T.rest) (hLast : T.last.size ≤ a) :
    QueryBounds T a fan 32 :=
  ⟨hRoots,hChild,(hShrink.depth_31 hRoot hLast).trans (Nat.mul_le_mul_left 32 (by omega))⟩

theorem CavityCover.shared_child {α : Type*} {R : Set Point}
    {coarse fine : Array (Node α)} (M : Mesh R fine) (hCov : CavityCover coarse fine)
    {i k : ℕ} {a b : Node α} (ha : coarse[i]? = some a) (hb : coarse[k]? = some b)
    (hAB : a.triangle.Overlaps b.triangle) : ∃ j, j ∈ a.children ∧ j ∈ b.children := by
  obtain ⟨q,hqa,hqb⟩ := hAB
  obtain ⟨j,hja,u,hu,hqu⟩ := hCov ha q (interior_subset hqa)
  have hOpen : IsOpen (interior a.triangle.closed ∩ interior b.triangle.closed) :=
    isOpen_interior.inter isOpen_interior
  obtain ⟨v,⟨_,hvb⟩,hvu⟩ := mem_closure_iff_nhds.mp (Triangle.mem_closure_interior hqu) _
    (hOpen.mem_nhds ⟨hqa,hqb⟩)
  obtain ⟨s,hsb,w,hw,hvw⟩ := hCov hb v (interior_subset hvb)
  obtain ⟨r,hru,hrw⟩ := mem_closure_iff_nhds.mp (Triangle.mem_closure_interior hvw) _
    (isOpen_interior.mem_nhds hvu)
  have he := M.separated hu hw ⟨r,hru,hrw⟩
  exact ⟨j,hja,he.symm ▸ hsb⟩

/-- Former cavity triangles cover their replacement triangles and vice
    versa. Local separation handles the triangles in each replacement.
    No separate all-pairs separation check across cavities is needed. -/
structure Retiling {α : Type*} (coarse fine : Array (Node α)) : Prop where
  coverage : CavityCover coarse fine
  reverse : ∀ {j : ℕ} {b : Node α}, fine[j]? = some b → ∀ q ∈ b.triangle.closed,
    ∃ (i : ℕ) (a : Node α), coarse[i]? = some a ∧ q ∈ a.triangle.closed
  inRange : ∀ {i j : ℕ} {a : Node α}, coarse[i]? = some a → j ∈ a.children → j < fine.size
  separated : ∀ {i k j : ℕ} {a b : Node α}, coarse[i]? = some a → coarse[k]? = some b →
    j ∈ a.children → j ∈ b.children → a.triangle.Overlaps b.triangle → i = k

theorem Retiling.certified {α : Type*} {R : Set Point} {coarse fine : Array (Node α)}
    (h : Retiling coarse fine) (M : Mesh R fine) : Mesh R coarse ∧ Links coarse fine := by
  refine ⟨⟨?_,?_⟩,Links.of_cavity M h.inRange h.coverage⟩
  · intro q hq
    obtain ⟨j,b,hb,hqb⟩ := M.cover q hq
    exact h.reverse hb q hqb
  · intro i k a b ha hb hAB
    obtain ⟨j,hja,hjb⟩ := CavityCover.shared_child M h.coverage ha hb hAB
    exact h.separated ha hb hja hjb hAB

inductive RetilingPlan {α : Type*} (R : Set Point) : Array (Node α) → List (Array (Node α)) → Prop
  | bottom {row} : Mesh R row → RetilingPlan R row []
  | step {coarse fine rest} : Retiling coarse fine → RetilingPlan R fine rest →
      RetilingPlan R coarse (fine :: rest)

theorem RetilingPlan.verified {α : Type*} {R : Set Point} {row : Array (Node α)}
    {rest : List (Array (Node α))} (h : RetilingPlan R row rest) : Verified R row rest := by
  induction h with
  | bottom M => exact .bottom M
  | step hRound _ ih =>
    obtain ⟨hMesh,hLinks⟩ := hRound.certified ih.mesh
    exact .more hMesh hLinks ih

end ConvexLean.AreaPointLocation
