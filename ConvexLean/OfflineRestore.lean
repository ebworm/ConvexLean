import ConvexLean.OfflineGaps

/-! Restore a parent's key roots on the return from a time child. The
    ordered update stream contains only the key blocks retained by that
    child. The two old halves are fallbacks for omitted blocks. -/
namespace ConvexLean.QueryAggregates.OfflineGaps

open Cost (Counted)
open SegmentQueries (Tree present present_append)

abbrev Updated := List (ℕ × Tree)

def blocks : List Piece → Updated
  | [] => []
  | .gap _ :: ps => blocks ps
  | .block i t :: ps => (i, t) :: blocks ps

def takeBlock (key : ℕ) (fallback : Tree) : Updated → Tree × Updated
  | [] => (fallback, [])
  | (i,t) :: fresh => if key = i then (t, fresh) else (fallback, (i,t) :: fresh)

structure Restored where
  store : Store
  pieces : List Piece
  remaining : Updated

def restore (g : Store) (ps : List Piece) (fresh : Updated) : Counted Restored :=
  match ps with
  | [] => ⟨⟨g, [], fresh⟩, 4⟩
  | .gap a :: ps =>
    let ans := restore g ps fresh
    ⟨⟨ans.out.store, .gap a :: ans.out.pieces, ans.out.remaining⟩, ans.steps + 8⟩
  | .block i (.leaf a) :: ps =>
    let picked := takeBlock i (.leaf a) fresh
    let ans := restore g ps picked.2
    ⟨⟨ans.out.store, .block i picked.1 :: ans.out.pieces, ans.out.remaining⟩, ans.steps + 16⟩
  | .block i (.branch width _ l r) :: ps =>
    let a := takeBlock (2 * i) l fresh
    let b := takeBlock (2 * i + 1) r a.2
    let merged := join g a.1.root b.1.root
    let ans := restore merged.1 ps b.2
    ⟨⟨ans.out.store, .block i (.branch width merged.2 a.1 b.1) :: ans.out.pieces, ans.out.remaining⟩,
      ans.steps + 36⟩

theorem restore_keys (g : Store) (ps : List Piece) (fresh : Updated) :
    keys (restore g ps fresh).out.pieces = keys ps := by
  induction ps generalizing g fresh with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | gap a => simp only [restore, keys, ih]
    | block i t => cases t <;> simp only [restore, keys, ih]

theorem restore_length (g : Store) (ps : List Piece) (fresh : Updated) :
    (restore g ps fresh).out.pieces.length = ps.length := by
  induction ps generalizing g fresh with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | gap a => simp only [restore, List.length_cons, ih]
    | block i t => cases t <;> simp only [restore, List.length_cons, ih]

theorem restore_steps (g : Store) (ps : List Piece) (fresh : Updated) :
    (restore g ps fresh).steps ≤ 36 * ps.length + 4 := by
  induction ps generalizing g fresh with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | gap a =>
      have h := ih g fresh
      simp only [restore, List.length_cons]
      omega
    | block i t =>
      cases t with
      | leaf a =>
        have h := ih g (takeBlock i (.leaf a) fresh).2
        simp only [restore, List.length_cons]
        omega
      | branch w a l r =>
        let left := takeBlock (2 * i) l fresh
        let right := takeBlock (2 * i + 1) r left.2
        let joined := join g left.1.root right.1.root
        have h := ih joined.1 right.2
        change (restore joined.1 ps right.2).steps + 36 ≤ _
        simp only [List.length_cons, Nat.mul_succ]
        omega

/-- The post-child aggregates for distinct pieces are disjoint. At a
    listed parent root, the retained halves and the unchanged halves have
    current contents and exactly the same subtree widths as before. -/
inductive Restorable (g : Store) : List Piece → Updated → Finset ℕ → Prop
  | nil : Restorable g [] [] ∅
  | gap {a ps fresh A B} : OptionalMatches g A a → Restorable g ps fresh B → Disjoint A B →
      Restorable g (.gap a :: ps) fresh (A ∪ B)
  | leaf {i old ps fresh B} :
      (takeBlock i (.leaf old) fresh).1.Valid g →
      Restorable g ps (takeBlock i (.leaf old) fresh).2 B →
      Disjoint (present (takeBlock i (.leaf old) fresh).1.contents) B →
      Restorable g (.block i (.leaf old) :: ps) fresh (present (takeBlock i (.leaf old) fresh).1.contents ∪ B)
  | fork {i w old l r ps fresh B} :
      w = (takeBlock (2 * i) l fresh).1.contents.length →
      (takeBlock (2 * i) l fresh).1.Valid g →
      (takeBlock (2 * i + 1) r (takeBlock (2 * i) l fresh).2).1.Valid g →
      Disjoint (present (takeBlock (2 * i) l fresh).1.contents)
        (present (takeBlock (2 * i + 1) r (takeBlock (2 * i) l fresh).2).1.contents) →
      Restorable g ps (takeBlock (2 * i + 1) r (takeBlock (2 * i) l fresh).2).2 B →
      Disjoint (present ((takeBlock (2 * i) l fresh).1.contents ++
        (takeBlock (2 * i + 1) r (takeBlock (2 * i) l fresh).2).1.contents)) B →
      Restorable g (.block i (.branch w old l r) :: ps) fresh
        (present ((takeBlock (2 * i) l fresh).1.contents ++
          (takeBlock (2 * i + 1) r (takeBlock (2 * i) l fresh).2).1.contents) ∪ B)

theorem Restorable.extend {g g' : Store} {ps : List Piece} {fresh : Updated} {A : Finset ℕ}
    (h : Restorable g ps fresh A) (he : Extends g g') (hf : Forward g') : Restorable g' ps fresh A := by
  induction h with
  | nil => exact .nil
  | gap hA _ hd ih => exact .gap (hA.extend he hf) ih hd
  | leaf hT _ hd ih => exact .leaf (hT.extend he hf) ih hd
  | fork hW hl hr hSep _ hd ih => exact .fork hW (hl.extend he hf) (hr.extend he hf) hSep ih hd

theorem restore_sound {g : Store} {ps : List Piece} {fresh : Updated} {A : Finset ℕ}
    (hg : Forward g) (h : Restorable g ps fresh A) :
    let ans := restore g ps fresh
    Extends g ans.out.store ∧ Forward ans.out.store ∧ Tracks ans.out.store ans.out.pieces A ∧ ans.out.remaining = [] := by
  induction ps generalizing g fresh A with
  | nil => cases h; exact ⟨Extends.refl g, hg, .nil, rfl⟩
  | cons p ps ih =>
    cases p with
    | gap a =>
      cases h with
      | gap hG hMore hD =>
        obtain ⟨he, hf, ht, hn⟩ := ih hg hMore
        exact ⟨he, hf, .cons (p := .gap a) (hG.extend he hf) ht hD, hn⟩
    | block i t =>
      cases t with
      | leaf old =>
        cases h with
        | leaf hLeaf hOther hD =>
          obtain ⟨he, hf, ht, hn⟩ := ih hg hOther
          exact ⟨he, hf, .cons (p := .block i _) ⟨hLeaf.extend he hf, rfl⟩ ht hD, hn⟩
      | branch w old l r =>
        cases h with
        | fork hWidth hL hR hSep hMore hD =>
          let left := takeBlock (2 * i) l fresh
          let right := takeBlock (2 * i + 1) r left.2
          let joined := join g left.1.root right.1.root
          have he := join_extends g left.1.root right.1.root
          have hJ := join_spec hg hL.matches hR.matches hSep
          have hT : (Tree.branch w joined.2 left.1 right.1).Valid joined.1 :=
            ⟨hWidth, hL.extend he hJ.1, hR.extend he hJ.1, hSep, by simpa only [present_append] using hJ.2⟩
          obtain ⟨he', hf', ht', hn⟩ := ih hJ.1 (hMore.extend he hJ.1)
          exact ⟨he.trans he', hf', .cons (p := .block i _) ⟨hT.extend he' hf', rfl⟩ ht' hD, hn⟩

end ConvexLean.QueryAggregates.OfflineGaps
