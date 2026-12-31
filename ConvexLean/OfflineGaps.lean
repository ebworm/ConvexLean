import ConvexLean.SegmentUpdates

/-! The ordered split and gap coalescence used between levels of the time tree. -/

namespace ConvexLean.QueryAggregates.OfflineGaps

open Cost (Counted)
open SegmentQueries (Tree present present_append)

inductive Piece
  | block (key : ℕ) (tree : Tree)
  | gap (root : Option ℕ)

def Piece.Valid (g : Store) (A : Finset ℕ) : Piece → Prop
  | .block _ t => Tree.Valid g t ∧ A = present t.contents
  | .gap a => OptionalMatches g A a

theorem Piece.Valid.extend {g g' : Store} {A : Finset ℕ} {p : Piece}
    (h : p.Valid g A) (he : Extends g g') (hf : Forward g') : p.Valid g' A := by
  cases p with
  | block => exact ⟨h.1.extend he hf, h.2⟩
  | gap => exact OptionalMatches.extend h he hf

inductive Tracks (g : Store) : List Piece → Finset ℕ → Prop
  | nil : Tracks g [] ∅
  | cons {p ps A B} : p.Valid g A → Tracks g ps B → Disjoint A B → Tracks g (p :: ps) (A ∪ B)

theorem Tracks.extend {g g' : Store} {ps : List Piece} {A : Finset ℕ}
    (h : Tracks g ps A) (he : Extends g g') (hf : Forward g') : Tracks g' ps A := by
  induction h with
  | nil => exact .nil
  | cons hp _ hd ih => exact .cons (hp.extend he hf) ih hd

def keys : List Piece → List ℕ
  | [] => []
  | .gap _ :: ps => keys ps
  | .block i _ :: ps => i :: keys ps

abbrev GapAnswer := Counted (Store × List Piece)

def coalesce (g : Store) (pending : Option ℕ) : List Piece → GapAnswer
  | [] => ⟨(g, [.gap pending]), 4⟩
  | .gap a :: ps =>
    let h := join g pending a
    let ans := coalesce h.1 h.2 ps
    ⟨ans.out, ans.steps + 16⟩
  | .block i t :: ps =>
    let ans := coalesce g none ps
    ⟨(ans.out.1, .gap pending :: .block i t :: ans.out.2), ans.steps + 12⟩

theorem coalesce_sound {g : Store} {pending : Option ℕ} {ps : List Piece} {A B : Finset ℕ}
    (hg : Forward g) (ha : OptionalMatches g A pending) (hb : Tracks g ps B) (hd : Disjoint A B) :
    let ans := coalesce g pending ps
    Extends g ans.out.1 ∧ Forward ans.out.1 ∧ Tracks ans.out.1 ans.out.2 (A ∪ B) := by
  induction ps generalizing A B g pending with
  | nil =>
    cases hb
    exact ⟨Extends.refl g, hg, Tracks.cons (p := .gap pending) ha Tracks.nil (by simp)⟩
  | cons p ps ih =>
    cases hb with
    | @cons _ _ C B hp ht hcb =>
      have hac : Disjoint A C := hd.mono_right Finset.subset_union_left
      have hab : Disjoint A B := hd.mono_right Finset.subset_union_right
      cases p with
      | gap a =>
        let j := join g pending a
        have hj := join_spec hg ha hp hac
        have he := join_extends g pending a
        have h' := ih hj.1 hj.2 (ht.extend he hj.1) (Finset.disjoint_union_left.mpr ⟨hab, hcb⟩)
        rcases h' with ⟨hg', hf', ht'⟩
        exact ⟨he.trans hg', hf', by simpa only [coalesce, Finset.union_assoc] using ht'⟩
      | block i t =>
        have h' := ih hg (A := ∅) (pending := none) rfl ht (by simp)
        rcases h' with ⟨hg', hf', ht'⟩
        have hTail : Tracks (coalesce g none ps).out.1 (coalesce g none ps).out.2 B := by simpa using ht'
        exact ⟨hg', hf', Tracks.cons (p := .gap pending) (OptionalMatches.extend ha hg' hf')
          (.cons (p := .block i t) (hp.extend hg' hf') hTail hcb) hd⟩

theorem coalesce_keys (g : Store) (pending : Option ℕ) (ps : List Piece) :
    keys (coalesce g pending ps).out.2 = keys ps := by
  induction ps generalizing g pending with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [coalesce, keys, ih]

theorem coalesce_steps (g : Store) (pending : Option ℕ) (ps : List Piece) :
    (coalesce g pending ps).steps ≤ 16 * ps.length + 4 := by
  induction ps generalizing g pending with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | gap a =>
      have h := ih (join g pending a).1 (join g pending a).2
      simp only [coalesce, List.length_cons, Nat.mul_succ]
      omega
    | block i t =>
      have h := ih g none
      simp only [coalesce, List.length_cons, Nat.mul_succ]
      omega

def chooseBlock (retain : ℕ → Bool) (i : ℕ) (t : Tree) : Piece :=
  if retain i then .block i t else .gap t.root

theorem chooseBlock_valid {g : Store} {t : Tree} (ht : Tree.Valid g t) (retain : ℕ → Bool) (i : ℕ) :
    (chooseBlock retain i t).Valid g (present t.contents) := by
  by_cases h : retain i = true
  · simp [chooseBlock, h, Piece.Valid, ht]
  · simp only [chooseBlock, h, Piece.Valid]
    exact ht.matches

def split (retain : ℕ → Bool) : List Piece → List Piece
  | [] => []
  | .gap a :: ps => .gap a :: split retain ps
  | .block i (.leaf a) :: ps => chooseBlock retain i (.leaf a) :: split retain ps
  | .block i (.branch _ _ l r) :: ps =>
    chooseBlock retain (2 * i) l :: chooseBlock retain (2 * i + 1) r :: split retain ps

theorem split_tracks {g : Store} {A : Finset ℕ} {ps : List Piece} (ht : Tracks g ps A) (retain : ℕ → Bool) :
    Tracks g (split retain ps) A := by
  induction ht with
  | nil => exact .nil
  | @cons p ps A B hp ht hd ih =>
    cases p with
    | gap a => exact .cons hp ih hd
    | block i t =>
      obtain ⟨hv, rfl⟩ := hp
      cases t with
      | leaf a => exact .cons (chooseBlock_valid hv retain i) ih hd
      | branch w a l r =>
        obtain ⟨_, hl, hr, hlr, _⟩ := hv
        change Disjoint (present (l.contents ++ r.contents)) B at hd
        rw [present_append] at hd
        have hdL := hd.mono_left Finset.subset_union_left
        have hdR := hd.mono_left Finset.subset_union_right
        change Tracks g (chooseBlock retain (2 * i) l :: chooseBlock retain (2 * i + 1) r :: split retain ps)
          (present (l.contents ++ r.contents) ∪ B)
        rw [present_append, Finset.union_assoc]
        exact .cons (chooseBlock_valid hl retain _) (.cons (chooseBlock_valid hr retain _) ih hdR)
          (Finset.disjoint_union_right.mpr ⟨hlr, hdL⟩)

theorem split_length (retain : ℕ → Bool) (ps : List Piece) : (split retain ps).length ≤ 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | gap => simp only [split, List.length_cons]; omega
    | block i t => cases t <;> simp only [split, List.length_cons] <;> omega

def refineChild (g : Store) (retain : ℕ → Bool) (ps : List Piece) : GapAnswer :=
  let a := coalesce g none (split retain ps)
  ⟨a.out, a.steps + 18 * ps.length⟩

theorem refineChild_verified {g : Store} {ps : List Piece} {A : Finset ℕ}
    (hg : Forward g) (ht : Tracks g ps A) (retain : ℕ → Bool) :
    let ans := refineChild g retain ps
    Extends g ans.out.1 ∧ Forward ans.out.1 ∧ Tracks ans.out.1 ans.out.2 A ∧
      keys ans.out.2 = keys (split retain ps) ∧ ans.steps ≤ 50 * ps.length + 4 := by
  have hs := coalesce_sound (A := ∅) hg (pending := none) rfl (split_tracks ht retain) (by simp)
  obtain ⟨he, hf, hr⟩ := hs
  refine ⟨he, hf, by simpa [refineChild] using hr, coalesce_keys g none _, ?_⟩
  have ha := coalesce_steps g none (split retain ps)
  have hb := Nat.mul_le_mul_left 16 (split_length retain ps)
  simp only [refineChild]
  omega

end ConvexLean.QueryAggregates.OfflineGaps
