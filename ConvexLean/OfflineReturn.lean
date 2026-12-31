import ConvexLean.OfflineLeafContents

/-! Exact contents when rebuilding the listed roots at a time parent.
    A return frame identifies the surviving child subtrees and the
    unchanged gaps and halves before the parent joins are made. -/
namespace ConvexLean.QueryAggregates.OfflineGaps

open SegmentQueries (Tree present present_append)

def halfLeft (i : ℕ) (l : Tree) (fresh : Updated) : Tree × Updated := takeBlock (2*i) l fresh

def halfRight (i : ℕ) (l r : Tree) (fresh : Updated) : Tree × Updated :=
  takeBlock (2*i+1) r (halfLeft i l fresh).2

inductive ReturnFrame (g : Store) (h : ℕ) : ℕ → List Piece → Updated → List (Option ℕ) → Prop
  | nil (base : ℕ) : ReturnFrame g h base [] [] []
  | gap {base a ps fresh xs ys} : OptionalMatches g (present xs) a →
      ReturnFrame g h (base+xs.length) ps fresh ys → ReturnFrame g h base (.gap a :: ps) fresh (xs++ys)
  | fork {base i w old l r ps fresh ys} : base = i * 2 ^ (h+1) → w = 2 ^ h →
      Depth h (halfLeft i l fresh).1 → (halfLeft i l fresh).1.Valid g →
      Depth h (halfRight i l r fresh).1 → (halfRight i l r fresh).1.Valid g →
      ReturnFrame g h (base+2^(h+1)) ps (halfRight i l r fresh).2 ys →
      ReturnFrame g h base (.block i (.branch w old l r) :: ps) fresh
        (((halfLeft i l fresh).1.contents ++ (halfRight i l r fresh).1.contents) ++ ys)

theorem ReturnFrame.extend {g g' : Store} {h base : ℕ} {ps : List Piece} {fresh : Updated}
    {xs : List (Option ℕ)} (hF : ReturnFrame g h base ps fresh xs) (he : Extends g g') (hf : Forward g') :
    ReturnFrame g' h base ps fresh xs := by
  induction hF with
  | nil => exact .nil _
  | gap ha _ ih => exact .gap (ha.extend he hf) ih
  | fork hB hW hl hlV hr hrV _ ih => exact .fork hB hW hl (hlV.extend he hf) hr (hrV.extend he hf) ih

theorem restore_contents {g : Store} {h base : ℕ} {ps : List Piece} {fresh : Updated}
    {xs : List (Option ℕ)} (hg : Forward g) (hF : ReturnFrame g h base ps fresh xs) (hu : UniqueOutputs xs) :
    let out := restore g ps fresh
    Extends g out.out.store ∧ Forward out.out.store ∧
      Contents out.out.store (h+1) base out.out.pieces xs ∧ out.out.remaining = [] := by
  induction ps generalizing g base fresh xs with
  | nil => cases hF; exact ⟨Extends.refl _, hg, .nil _, rfl⟩
  | cons p ps ih =>
    cases p with
    | gap a =>
      cases hF with
      | gap hA hT =>
        obtain ⟨_, hY, _⟩ := uniqueOutputs_append hu
        obtain ⟨he, hf, hC, hn⟩ := ih hg hT hY
        exact ⟨he, hf, .gap (hA.extend he hf) hC, hn⟩
    | block i t =>
      cases t with
      | leaf a => cases hF
      | branch w old l r =>
        cases hF with
        | fork hB hW hl hlV hr hrV hTail =>
          let left := halfLeft i l fresh
          let right := halfRight i l r fresh
          let joined := join g left.1.root right.1.root
          obtain ⟨hHead, hPost, _⟩ := uniqueOutputs_append hu
          have hDis := (uniqueOutputs_append hHead).2.2
          have hJoin := join_spec hg hlV.matches hrV.matches hDis
          have hE := join_extends g left.1.root right.1.root
          obtain ⟨he, hf, hC, hn⟩ := ih hJoin.1 (hTail.extend hE hJoin.1) hPost
          have hDepth : Depth (h+1) (.branch w joined.2 left.1 right.1) := ⟨hW, hl, hr⟩
          have hValid : (Tree.branch w joined.2 left.1 right.1).Valid joined.1 :=
            ⟨hW.trans hl.contents_length.symm, hlV.extend hE hJoin.1,
              hrV.extend hE hJoin.1, hDis, by simpa only [present_append] using hJoin.2⟩
          exact ⟨hE.trans he, hf, .block hB hDepth (hValid.extend he hf) hDepth.contents_length hC, hn⟩

end ConvexLean.QueryAggregates.OfflineGaps
