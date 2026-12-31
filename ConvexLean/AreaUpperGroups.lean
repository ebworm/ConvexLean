import ConvexLean.AreaRotatedSupport

/-! Evaluate sorted cut groups whose input sites inherit general position. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

abbrev upperGroupSites (g : List Item) : Prop := UpperBucketSites ((splitItems g).out.1.map rotateBucketWrite)

def runUpperGroups (builder : UpperHullBuilder) (groups : List (List Item))
    (admissible : ∀ g ∈ groups, upperGroupSites g) : Counted (List Answer) :=
  match groups with
  | [] => ⟨[], 4⟩
  | g :: gs =>
    let data := splitItems g
    let here := runRotatedSupport builder data.out.1 data.out.2 (admissible g List.mem_cons_self)
    let rest := runUpperGroups builder gs (fun v hv => admissible v (List.mem_cons_of_mem _ hv))
    ⟨here.out ++ rest.out, data.steps + here.steps + rest.steps + 4 * here.out.length + 8⟩

theorem runUpperGroups_mem (builder : UpperHullBuilder) (groups : List (List Item))
    (admissible : ∀ g ∈ groups, upperGroupSites g) (a : Answer) :
    a ∈ (runUpperGroups builder groups admissible).out ↔
      ∃ g, ∃ hg : g ∈ groups,
        a ∈ (runRotatedSupport builder (splitItems g).out.1 (splitItems g).out.2 (admissible g hg)).out := by
  induction groups with
  | nil => simp [runUpperGroups]
  | cons g gs ih =>
    simp only [runUpperGroups, List.mem_append, ih]
    constructor
    · rintro (hHead | ⟨v, hv, hRest⟩)
      · exact ⟨g, List.mem_cons_self, hHead⟩
      · exact ⟨v, List.mem_cons_of_mem _ hv, hRest⟩
    · rintro ⟨v, hv, hAnswer⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl hAnswer
      · exact Or.inr ⟨v, hv, hAnswer⟩

theorem runUpperGroups_length (builder : UpperHullBuilder) (groups : List (List Item))
    (admissible : ∀ g ∈ groups, upperGroupSites g) :
    (runUpperGroups builder groups admissible).out.length ≤ groups.flatten.length := by
  induction groups with
  | nil => simp [runUpperGroups]
  | cons g gs ih =>
    have hLen := congrArg List.length (runRotatedSupport_queryOrder builder (splitItems g).out.1
      (splitItems g).out.2 (admissible g List.mem_cons_self))
    simp only [List.length_map] at hLen
    have hSize := (splitItems_spec g).1
    have hTail := ih (fun v hv => admissible v (List.mem_cons_of_mem _ hv))
    simp only [runUpperGroups, List.length_append, List.flatten_cons, hLen]
    omega

private theorem groupLog2Mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases hz : a = 0
  · simp [hz]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero hz).trans_le h).ne').mpr ((Nat.log2_self_le hz).trans h)

theorem runUpperGroups_steps (builder : UpperHullBuilder) (groups : List (List Item))
    (admissible : ∀ g ∈ groups, upperGroupSites g) (cap : ℕ) (hCap : ∀ g ∈ groups, g.length ≤ cap)
    (hNonempty : [] ∉ groups) :
    (runUpperGroups builder groups admissible).steps ≤
      ((builder.factor + 500070) * (cap.log2 + 2) + 28) * groups.flatten.length + 4 := by
  induction groups with
  | nil => simp [runUpperGroups]
  | cons g gs ih =>
    let data := splitItems g
    let here := runRotatedSupport builder data.out.1 data.out.2 (admissible g List.mem_cons_self)
    let goodTail : ∀ g ∈ gs, upperGroupSites g := fun v hv => admissible v (List.mem_cons_of_mem _ hv)
    let rest := runUpperGroups builder gs goodTail
    obtain ⟨hSize, hSplit⟩ := splitItems_spec g
    change data.out.1.length + data.out.2.length = g.length at hSize
    change data.steps = 8 * g.length + 4 at hSplit
    have hLen : here.out.length = data.out.2.length := by
      have hOrder := congrArg List.length (runRotatedSupport_queryOrder builder data.out.1 data.out.2
        (admissible g List.mem_cons_self))
      simpa only [List.length_map] using hOrder
    have hHere := runRotatedSupport_steps builder data.out.1 data.out.2 (admissible g List.mem_cons_self)
    change here.steps ≤ _ at hHere
    rw [hSize] at hHere
    have hLog := Nat.add_le_add_right (groupLog2Mono (hCap g List.mem_cons_self)) 2
    let C := (builder.factor + 500070) * (cap.log2 + 2)
    have hBound : here.steps ≤ C * g.length + 4 := calc
      _ ≤ (builder.factor + 500070) * (g.length * (g.length.log2 + 2)) + 4 := hHere
      _ ≤ (builder.factor + 500070) * (g.length * (cap.log2 + 2)) + 4 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLog)) _
      _ = _ := by unfold C; ac_rfl
    have hPos : 0 < g.length := List.length_pos_iff.mpr fun he => hNonempty (he ▸ List.mem_cons_self)
    have hGroup : data.steps + here.steps + 4 * here.out.length + 8 ≤ (C + 28) * g.length := by
      rw [Nat.add_mul]
      omega
    have hRest := ih goodTail (fun v hv => hCap v (List.mem_cons_of_mem _ hv))
      (fun hz => hNonempty (List.mem_cons_of_mem _ hz))
    change rest.steps ≤ (C + 28) * gs.flatten.length + 4 at hRest
    change data.steps + here.steps + rest.steps + 4 * here.out.length + 8 ≤
      (C + 28) * (g ++ gs.flatten).length + 4
    rw [List.length_append, Nat.mul_add]
    omega

end
end ConvexLean.AreaBuckets
