import ConvexLean.OfflineFrame

/-! The contents of each gap are retained in the proof, while the
    runtime representation keeps only its aggregate pointer. -/
namespace ConvexLean.QueryAggregates.OfflineGaps

open SegmentQueries (Tree present present_append)

inductive Contents (g : Store) (h : ℕ) : ℕ → List Piece → List (Option ℕ) → Prop
  | nil (base : ℕ) : Contents g h base [] []
  | gap {base a ps xs ys} : OptionalMatches g (present xs) a → Contents g h (base+xs.length) ps ys →
      Contents g h base (.gap a :: ps) (xs ++ ys)
  | block {base i t ps ys} : base = i * 2 ^ h → Depth h t → t.Valid g → t.contents.length = 2 ^ h →
      Contents g h (base + 2 ^ h) ps ys → Contents g h base (.block i t :: ps) (t.contents ++ ys)

theorem Contents.extend {g g' : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hv : Contents g h base ps xs) (he : Extends g g') (hf : Forward g') : Contents g' h base ps xs := by
  induction hv with
  | nil => exact .nil _
  | gap ha _ ih => exact .gap (ha.extend he hf) ih
  | block hb hD hV hL _ ih => exact .block hb hD (hV.extend he hf) hL ih

def UniqueOutputs (xs : List (Option ℕ)) : Prop := (xs.filterMap id).Nodup

theorem uniqueOutputs_append {xs ys : List (Option ℕ)} (h : UniqueOutputs (xs ++ ys)) :
    UniqueOutputs xs ∧ UniqueOutputs ys ∧ Disjoint (present xs) (present ys) := by
  rw [UniqueOutputs, List.filterMap_append, List.nodup_append] at h
  refine ⟨h.1, h.2.1, Finset.disjoint_left.mpr (fun v hl hr => ?_)⟩
  exact h.2.2 v (List.mem_toFinset.mp hl) v (List.mem_toFinset.mp hr) rfl

theorem Contents.tracks {g : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hv : Contents g h base ps xs) (hu : UniqueOutputs xs) : Tracks g ps (present xs) := by
  induction hv with
  | nil => exact .nil
  | gap ha ht ih =>
    obtain ⟨_, hY, hd⟩ := uniqueOutputs_append hu
    simpa only [present_append] using Tracks.cons (p := .gap _) ha (ih hY) hd
  | block hb hD hV hL ht ih =>
    obtain ⟨_, hY, hd⟩ := uniqueOutputs_append hu
    simpa only [present_append] using Tracks.cons (p := .block _ _) ⟨hV, rfl⟩ (ih hY) hd

theorem contents_restrict {g : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hv : Contents g h base ps xs) (wanted : List ℕ) : Contents g h base (restrict wanted ps).out.1 xs := by
  induction hv generalizing wanted with
  | nil => exact .nil _
  | gap ha _ ih => exact .gap ha (ih wanted)
  | @block base i t ps ys hb hD hV hL ht ih =>
    by_cases he : wanted.head? = some i
    · simpa only [restrict, ite_eq_left he] using Contents.block hb hD hV hL (ih wanted.tail)
    · have hTail : Contents g h (base + t.contents.length) (restrict wanted ps).out.1 ys := by
        rw [hL]
        exact ih wanted
      simpa only [restrict, ite_eq_right he] using Contents.gap hV.matches hTail

theorem contents_coalesce {g : Store} {h base : ℕ} {ps : List Piece} {xs pre : List (Option ℕ)}
    {gap : Option ℕ} (hg : Forward g) (ha : OptionalMatches g (present pre) gap)
    (hv : Contents g h (base + pre.length) ps xs) (hu : UniqueOutputs (pre ++ xs)) :
    let out := coalesce g gap ps
    Extends g out.out.1 ∧ Forward out.out.1 ∧ Contents out.out.1 h base out.out.2 (pre ++ xs) := by
  induction ps generalizing g base xs pre gap with
  | nil =>
    cases hv
    exact ⟨Extends.refl g, hg, .gap ha (.nil _)⟩
  | cons p ps ih =>
    cases p with
    | gap a =>
      cases hv with
      | gap hA hTail =>
        rename_i part post
        have hu' : UniqueOutputs ((pre ++ part) ++ post) := by simpa only [List.append_assoc] using hu
        obtain ⟨_, _, hD⟩ := uniqueOutputs_append hu
        have hDis : Disjoint (present pre) (present part) := hD.mono_right
          (by rw [present_append]; exact Finset.subset_union_left)
        have hJ := join_spec hg ha hA hDis
        have hE := join_extends g gap a
        have hT := hTail.extend hE hJ.1
        rw [Nat.add_assoc, ← List.length_append] at hT
        have hM : OptionalMatches (join g gap a).1 (present (pre ++ part)) (join g gap a).2 := by
          simpa only [present_append] using hJ.2
        obtain ⟨he, hf, hC⟩ := ih hJ.1 hM hT hu'
        exact ⟨hE.trans he, hf, by simpa only [coalesce, List.append_assoc] using hC⟩
    | block i t =>
      cases hv with
      | block hBase hD hV hL hTail =>
        obtain ⟨_, hU, _⟩ := uniqueOutputs_append hu
        obtain ⟨_, hPost, _⟩ := uniqueOutputs_append hU
        obtain ⟨he, hf, hC⟩ := ih hg (pre := []) (gap := none) rfl
          (by simpa using hTail) (by simpa using hPost)
        exact ⟨he, hf, .gap (ha.extend he hf) (.block hBase hD (hV.extend he hf) hL hC)⟩

theorem Depth.contents_length {h : ℕ} {t : Tree} (ht : Depth h t) : t.contents.length = 2 ^ h := by
  induction h generalizing t with
  | zero => cases t with | leaf a => rfl | branch => exact False.elim ht
  | succ h ih =>
    cases t with
    | leaf a => exact False.elim ht
    | branch w a l r =>
      change (l.contents ++ r.contents).length = 2 ^ (h+1)
      rw [List.length_append, ih ht.2.1, ih ht.2.2, Nat.pow_succ, Nat.mul_two]

theorem contents_split {g : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hv : Contents g (h+1) base ps xs) : Contents g h base (split (fun _ => true) ps) xs := by
  induction hv with
  | nil => exact .nil _
  | gap ha hTail ih => exact .gap ha ih
  | @block base i t ps ys hb hD hV hL ht ih =>
    cases t with
    | leaf a => exact False.elim hD
    | branch w a l r =>
      have hB : base = (2 * i) * 2 ^ h := by
        rw [hb, Nat.pow_succ']
        ac_rfl
      have hBr : base + 2 ^ h = (2 * i + 1) * 2 ^ h := by rw [hB, Nat.add_mul, Nat.one_mul]
      have hTail : Contents g h (base + 2 ^ h + 2 ^ h) (split (fun _ => true) ps) ys := by
        simpa only [Nat.add_assoc, ← Nat.mul_two, ← Nat.pow_succ] using ih
      have hR := Contents.block hBr hD.2.2 hV.2.2.1 hD.2.2.contents_length hTail
      have hL := Contents.block hB hD.2.1 hV.2.1 hD.2.1.contents_length hR
      simpa only [split, chooseBlock, ite_true, Tree.contents, List.append_assoc] using hL

theorem refineListed_contents {g : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hg : Forward g) (hv : Contents g (h+1) base ps xs) (hu : UniqueOutputs xs) (wanted : List ℕ) :
    let ans := refineListed g wanted ps
    Extends g ans.out.1 ∧ Forward ans.out.1 ∧ Contents ans.out.1 h base ans.out.2 xs := by
  have hR := contents_restrict (contents_split hv) wanted
  have hC := contents_coalesce (base := base) (pre := []) (gap := none) hg rfl
    (by simpa using hR) (by simpa using hu)
  simpa only [refineListed, List.nil_append] using hC

end ConvexLean.QueryAggregates.OfflineGaps
