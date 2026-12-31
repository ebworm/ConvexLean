import ConvexLean.OfflineRun

/-! The structural part of the offline traversal invariant. Key blocks at
    time height `h` are complete key subtrees of height `h`. The piece
    list has one gap between neighboring blocks and at either end. -/
namespace ConvexLean.QueryAggregates.OfflineGaps

open SegmentQueries (Tree)

def Depth : ℕ → Tree → Prop
  | 0, .leaf _ => True
  | h+1, .branch width _ l r => width = 2 ^ h ∧ Depth h l ∧ Depth h r
  | _, _ => False

def Piece.Depth (h : ℕ) : Piece → Prop
  | .gap _ => True
  | .block _ t => OfflineGaps.Depth h t

inductive Frame (h : ℕ) : List Piece → Prop
  | empty (a : Option ℕ) : Frame h [.gap a]
  | cons (a : Option ℕ) (i : ℕ) {t : Tree} {ps : List Piece} : Depth h t → Frame h ps →
    Frame h (.gap a :: .block i t :: ps)

theorem Frame.depths {h : ℕ} {ps : List Piece} (f : Frame h ps) : ∀ p ∈ ps, p.Depth h := by
  induction f with
  | empty a => intro p hp; obtain rfl := List.mem_singleton.mp hp; trivial
  | cons a i ht hp ih =>
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hm
    · trivial
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ht
    · exact ih p hm

theorem split_depths {h : ℕ} {ps : List Piece} (f : ∀ p ∈ ps, p.Depth (h+1)) :
    ∀ q ∈ split (fun _ => true) ps, q.Depth h := by
  induction ps with
  | nil => simp [split]
  | cons p ps ih =>
    have hTail : ∀ q ∈ split (fun _ => true) ps, q.Depth h := ih (fun a ha => f a (List.mem_cons_of_mem _ ha))
    cases p with
    | gap a =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · trivial
      · exact hTail _ hq
    | block i t =>
      have ht := f (.block i t) (by simp)
      cases t with
      | leaf a => exact False.elim ht
      | branch w a l r =>
        intro q hq
        simp only [split, chooseBlock, ite_true, List.mem_cons] at hq
        rcases hq with rfl | rfl | hq
        · exact ht.2.1
        · exact ht.2.2
        · exact hTail _ hq

theorem restrict_depths {h : ℕ} {ps : List Piece} (f : ∀ p ∈ ps, p.Depth h) (wanted : List ℕ) :
    ∀ q ∈ (restrict wanted ps).out.1, q.Depth h := by
  induction ps generalizing wanted with
  | nil => simp [restrict]
  | cons p ps ih =>
    have hPush (wanted : List ℕ) := ih (fun p hp => f p (List.mem_cons_of_mem _ hp)) wanted
    cases p with
    | gap a =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · trivial
      · exact hPush wanted _ hq
    | block i t =>
      by_cases he : wanted.head? = some i
      · intro q hq
        simp only [restrict, ite_eq_left he, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact f _ (by simp)
        · exact hPush wanted.tail _ hq
      · intro q hq
        simp only [restrict, ite_eq_right he, List.mem_cons] at hq
        rcases hq with rfl | hq
        · trivial
        · exact hPush wanted _ hq

theorem coalesce_frame {h : ℕ} {ps : List Piece} (f : ∀ p ∈ ps, p.Depth h) (g : Store) (pending : Option ℕ) :
    Frame h (coalesce g pending ps).out.2 := by
  induction ps generalizing g pending with
  | nil => exact .empty _
  | cons p ps ih =>
    have hTail (g : Store) (a : Option ℕ) := ih (fun p hp => f p (List.mem_cons_of_mem _ hp)) g a
    cases p with
    | gap a => exact hTail _ _
    | block i t => exact .cons pending i (f (.block i t) (by simp)) (hTail g none)

theorem refineListed_frame {g : Store} {ps : List Piece} {h : ℕ} (f : Frame (h+1) ps) (keys : List ℕ) :
    Frame h (refineListed g keys ps).out.2 :=
  coalesce_frame (restrict_depths (split_depths f.depths) keys) g none

theorem split_keys_frame {h : ℕ} {ps : List Piece} (f : Frame (h+1) ps) :
    keys (split (fun _ => true) ps) = (keys ps).flatMap fun i => [2 * i, 2 * i + 1] := by
  induction f with
  | empty a => rfl
  | @cons a i t ps ht hp ih =>
    cases t with
    | leaf z => exact False.elim ht
    | branch w z l r => simp only [split, keys, chooseBlock, ite_true, List.flatMap_cons, List.cons_append,
        List.nil_append, ih]

theorem split_keys_frame_order {h : ℕ} {ps : List Piece} (f : Frame (h+1) ps)
    (hk : (keys ps).Pairwise (· < ·)) : (keys (split (fun _ => true) ps)).Pairwise (· < ·) := by
  rw [split_keys_frame f, List.pairwise_flatMap]
  refine ⟨fun i _ => by simp, hk.imp ?_⟩
  intro a b hab x hx y hy
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

theorem frame_length {h : ℕ} {ps : List Piece} (f : Frame h ps) : ps.length = 2 * (keys ps).length + 1 := by
  induction f with
  | empty a => rfl
  | cons a i ht hp ih => simp only [List.length_cons, keys, ih, Nat.mul_succ]

theorem Frame.updated_depths {h : ℕ} {ps : List Piece} (f : Frame h ps) : ∀ u ∈ blocks ps, Depth h u.2 := by
  induction f with
  | empty a => simp [blocks]
  | cons a i ht hp ih =>
    intro u hu
    simp only [blocks, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ht
    · exact ih u hu

private theorem takeBlock_depth {h key : ℕ} {t : Tree} {fresh : Updated}
    (ht : Depth h t) (hf : ∀ u ∈ fresh, Depth h u.2) :
    Depth h (takeBlock key t fresh).1 ∧ ∀ u ∈ (takeBlock key t fresh).2, Depth h u.2 := by
  cases fresh with
  | nil => exact ⟨ht, by simp [takeBlock]⟩
  | cons head rest =>
    obtain ⟨i,b⟩ := head
    by_cases he : key = i
    · simp only [takeBlock, ite_eq_left he]
      exact ⟨hf (i,b) (by simp), fun u hu => hf u (List.mem_cons_of_mem _ hu)⟩
    · simpa only [takeBlock, ite_eq_right he] using And.intro ht hf

theorem restore_frame {h : ℕ} {ps children : List Piece} (f : Frame (h+1) ps) (ch : Frame h children) (g : Store) :
    Frame (h+1) (restore g ps (blocks children)).out.pieces := by
  have hc := ch.updated_depths
  generalize blocks children = fresh at hc ⊢
  induction f generalizing fresh g with
  | empty a => exact .empty a
  | @cons a i t ps ht hp ih =>
    cases t with
    | leaf z => exact False.elim ht
    | branch w z l r =>
      let left := takeBlock (2*i) l fresh
      let right := takeBlock (2*i+1) r left.2
      have hL := takeBlock_depth (key := 2*i) ht.2.1 hc
      have hR := takeBlock_depth (key := 2*i+1) ht.2.2 hL.2
      exact .cons a i ⟨ht.1, hL.1, hR.1⟩ (ih (join g left.1.root right.1.root).1 right.2 hR.2)

end ConvexLean.QueryAggregates.OfflineGaps
