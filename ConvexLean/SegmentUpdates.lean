import ConvexLean.SegmentQueries

/-! Fresh writes and arrivals for the range-aggregate segment tree. -/

namespace ConvexLean.QueryAggregates.SegmentQueries

open Cost (Counted)

theorem Tree.Valid.output {g : Store} {t : Tree} (h : Tree.Valid g t) {v : ℕ}
    (hv : v ∈ present t.contents) : Output g v := by
  have hm := h.matches
  cases ht : t.root with
  | none =>
    rw [ht] at hm
    exact (Finset.notMem_empty v (hm ▸ hv)).elim
  | some a =>
    rw [ht] at hm
    exact hm.outputs_valid v hv

def Tree.replace (t : Tree) (k : ℕ) (v : Option ℕ) : List (Option ℕ) :=
  match t with
  | .leaf a => [if k = 0 then v else a]
  | .branch width _ l r =>
    if k < width then l.replace k v ++ r.contents else l.contents ++ r.replace (k - width) v

theorem Tree.replace_length (t : Tree) (k : ℕ) (v : Option ℕ) :
    (t.replace k v).length = t.contents.length := by
  induction t generalizing k with
  | leaf => rfl
  | branch w a l r ihl ihr =>
    by_cases h : k < w <;> simp [Tree.replace, Tree.contents, h, ihl, ihr]

theorem Tree.replace_present (t : Tree) (k v : ℕ) :
    present (t.replace k (some v)) ⊆ insert v (present t.contents) := by
  induction t generalizing k with
  | leaf a =>
    by_cases h : k = 0 <;> simp [Tree.replace, Tree.contents, h, present]
  | branch w a l r ihl ihr =>
    by_cases h : k < w
    · simp only [Tree.replace, h, if_true, Tree.contents, present_append]
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_insert.mp (ihl k ha) with rfl | ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)
    · simp only [Tree.replace, h, if_false, Tree.contents, present_append]
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)
      · rcases Finset.mem_insert.mp (ihr (k - w) ha) with rfl | ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)

private theorem disjoint_replace_left {t u : Tree} {v : ℕ}
    (hd : Disjoint (present t.contents) (present u.contents)) (hv : v ∉ present u.contents) (k : ℕ) :
    Disjoint (present (t.replace k (some v))) (present u.contents) := by
  apply Finset.disjoint_left.mpr
  intro a ha hu
  rcases Finset.mem_insert.mp (t.replace_present k v ha) with rfl | ht
  · exact hv hu
  · exact Finset.disjoint_left.mp hd ht hu

abbrev WriteAnswer := Counted (Store × Tree)

def writeAt (g : Store) (t : Tree) (k v : ℕ) : WriteAnswer :=
  match t with
  | .leaf a => ⟨(g, .leaf (if k = 0 then some v else a)), 7⟩
  | .branch w _ l r =>
    if k < w then
      let a := writeAt g l k v
      let b := join a.out.1 a.out.2.root r.root
      ⟨(b.1, .branch w b.2 a.out.2 r), a.steps + 23⟩
    else
      let a := writeAt g r (k - w) v
      let b := join a.out.1 l.root a.out.2.root
      ⟨(b.1, .branch w b.2 l a.out.2), a.steps + 23⟩

structure WriteSound (g : Store) (t : Tree) (k v : ℕ) (ans : WriteAnswer) : Prop where
  growth : Extends g ans.out.1
  forward : Forward ans.out.1
  valid : Tree.Valid ans.out.1 ans.out.2
  contents : ans.out.2.contents = t.replace k (some v)
  height : ans.out.2.height = t.height

theorem writeAt_sound {g : Store} {t : Tree} {v : ℕ} (hg : Forward g) (ht : Tree.Valid g t)
    (hnew : Matches g {v} v) (hfresh : v ∉ present t.contents) (k : ℕ) :
    WriteSound g t k v (writeAt g t k v) := by
  induction t generalizing g k with
  | leaf a =>
    have hLeaf : Tree.Valid g (.leaf (some v)) := by simpa [Tree.Valid, present, OptionalMatches] using hnew
    by_cases h : k = 0
    · simpa [writeAt, h, Tree.contents, Tree.replace] using
        (show WriteSound g (.leaf a) k v ⟨(g, .leaf (some v)), 7⟩ from
          ⟨Extends.refl g, hg, hLeaf, by simp [h, Tree.replace, Tree.contents], rfl⟩)
    · simpa [writeAt, h] using
        (show WriteSound g (.leaf a) k v ⟨(g, .leaf a), 7⟩ from
          ⟨Extends.refl g, hg, ht, by simp [h, Tree.replace, Tree.contents], rfl⟩)
  | branch w a l r ihl ihr =>
    obtain ⟨hw, hl, hr, hd, _⟩ := ht
    have hfl : v ∉ present l.contents := fun hv => hfresh (by simp [Tree.contents, hv])
    have hfr : v ∉ present r.contents := fun hv => hfresh (by simp [Tree.contents, hv])
    by_cases h : k < w
    · let x := writeAt g l k v
      have hx := ihl hg hl hnew hfl k
      have hOther := hr.extend hx.growth hx.forward
      have hSep : Disjoint (present x.out.2.contents) (present r.contents) := by
        rw [hx.contents]
        exact disjoint_replace_left hd hfr k
      have hJ := join_spec hx.forward hx.valid.matches hOther.matches hSep
      have hExt := join_extends x.out.1 x.out.2.root r.root
      rw [writeAt, if_pos h]
      refine ⟨hx.growth.trans hExt, hJ.1, ⟨?_, hx.valid.extend hExt hJ.1,
        hOther.extend hExt hJ.1, hSep, ?_⟩, ?_, ?_⟩
      · rw [hx.contents, Tree.replace_length, hw]
      · simpa only [present_append] using hJ.2
      · simp [Tree.contents, Tree.replace, h, hx.contents]
      · simp [Tree.height, hx.height]
    · let x := writeAt g r (k - w) v
      have hx := ihr hg hr hnew hfr (k - w)
      have hOther := hl.extend hx.growth hx.forward
      have hSep : Disjoint (present l.contents) (present x.out.2.contents) := by
        rw [hx.contents]
        exact (disjoint_replace_left hd.symm hfl (k - w)).symm
      have hJ := join_spec hx.forward hOther.matches hx.valid.matches hSep
      have hExt := join_extends x.out.1 l.root x.out.2.root
      rw [writeAt, if_neg h]
      refine ⟨hx.growth.trans hExt, hJ.1, ⟨hw, hOther.extend hExt hJ.1,
        hx.valid.extend hExt hJ.1, hSep, ?_⟩, ?_, ?_⟩
      · simpa only [present_append] using hJ.2
      · simp [Tree.contents, Tree.replace, h, hx.contents]
      · simp [Tree.height, hx.height]

theorem writeAt_steps (g : Store) (t : Tree) (k v : ℕ) :
    (writeAt g t k v).steps ≤ 23 * t.height + 7 := by
  induction t generalizing k with
  | leaf => rfl
  | branch w a l r ihl ihr =>
    by_cases h : k < w
    · simp only [writeAt, if_pos h, Tree.height, Nat.mul_succ]
      have hm := Nat.mul_le_mul_left 23 (Nat.le_max_left l.height r.height)
      have hs := ihl k
      omega
    · simp only [writeAt, if_neg h, Tree.height, Nat.mul_succ]
      have hm := Nat.mul_le_mul_left 23 (Nat.le_max_right l.height r.height)
      have hs := ihr (k - w)
      omega

def writeFresh (g : Store) (t : Tree) (k : ℕ) : WriteAnswer :=
  let a := writeAt (g.push ⟨true, []⟩) t k g.size
  ⟨a.out, a.steps + 6⟩

theorem writeFresh_verified {g : Store} {t : Tree} (hg : Forward g) (ht : Tree.Valid g t) (k : ℕ) :
    WriteSound g t k g.size (writeFresh g t k) ∧ (writeFresh g t k).steps ≤ 23 * t.height + 13 := by
  have hfresh : g.size ∉ present t.contents := fun hv => (Nat.lt_irrefl _ (ht.output hv).1)
  have hp := forward_push (entry := ⟨true, []⟩) hg (by simp)
  have he := Extends.push g ⟨true, []⟩
  have hs := writeAt_sound hp (ht.extend he hp) (matches_fresh_output g hg) hfresh k
  have hSteps := writeAt_steps (g.push ⟨true, []⟩) t k g.size
  refine ⟨⟨he.trans hs.growth, hs.forward, hs.valid, hs.contents, hs.height⟩, ?_⟩
  simpa [writeFresh] using Nat.add_le_add_right hSteps 6

end ConvexLean.QueryAggregates.SegmentQueries
