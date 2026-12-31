import ConvexLean.OfflineLocation

/-! The values at keys outside a child’s selected blocks stay fixed.
    The surviving child blocks describe the other slices of the array. -/
namespace ConvexLean.QueryAggregates.OfflineGaps

open SegmentQueries (Tree)

structure BlockPatch (g : Store) (h base : ℕ) (before after : List (Option ℕ)) (fresh : Updated) : Prop where
  length_eq : before.length = after.length
  ordered : (fresh.map Prod.fst).Pairwise (· < ·)
  bounds : ∀ (i : ℕ) (t : Tree), (i,t) ∈ fresh →
    base ≤ i * 2 ^ h ∧ i * 2 ^ h + 2 ^ h ≤ base + before.length
  valid : ∀ (i : ℕ) (t : Tree), (i,t) ∈ fresh → t.Valid g ∧ Depth h t
  slices : ∀ (i : ℕ) (t : Tree), (i,t) ∈ fresh →
    (after.drop (i * 2 ^ h - base)).take (2 ^ h) = t.contents
  unchanged : ∀ v < before.length, (base+v) / 2 ^ h ∉ fresh.map Prod.fst → before[v]? = after[v]?

theorem BlockPatch.of_contents {g : Store} {h base : ℕ} {ps : List Piece} {old new : List (Option ℕ)}
    (hC : Contents g h base ps new) (hLen : old.length = new.length)
    (hUn : ∀ v < old.length, (base+v) / 2 ^ h ∉ keys ps → old[v]? = new[v]?) :
    BlockPatch g h base old new (blocks ps) := by
  refine ⟨hLen, ?_, ?_, ?_, ?_, ?_⟩
  · exact keys_eq_blocks ps ▸ hC.ordered
  · intro i t hm
    rw [hLen]
    exact hC.block_bounds hm
  · intro i t hm
    exact ⟨(hC.block_valid hm).1, (hC.block_valid hm).2.1⟩
  · intro i t hm
    exact hC.block_slice hm
  · exact keys_eq_blocks ps ▸ hUn

private theorem div_eq_for_block {h i a : ℕ}
    (hLo : i * 2 ^ h ≤ a) (hHi : a < i * 2 ^ h + 2 ^ h) : a / 2 ^ h = i := by
  have hp : 0 < (2 : ℕ)^h := Nat.pow_pos (by decide)
  have hl := (Nat.le_div_iff_mul_le hp).mpr hLo
  have hu := (Nat.div_lt_iff_lt_mul hp).mpr (show a < (i+1)*2^h by simpa [Nat.succ_mul] using hHi)
  omega

theorem BlockPatch.unchanged_prefix {g : Store} {h base : ℕ} {old new : List (Option ℕ)} {fresh : Updated}
    (hP : BlockPatch g h base old new fresh) {m : ℕ} (hm : m ≤ old.length)
    (hFresh : ∀ i ∈ fresh.map Prod.fst, base + m ≤ i * 2 ^ h) : old.take m = new.take m := by
  apply List.ext_getElem
  · simpa [List.length_take, hP.length_eq]
  · intro i ho hn
    have hi : i < m := ho.trans_le (List.length_take_le _ _)
    have hI : i < old.length := hi.trans_le hm
    have hI' : i < new.length := hI.trans_le hP.length_eq.le
    have hNone : (base+i)/2^h ∉ fresh.map Prod.fst := by
      intro hMem
      have hBound := hFresh _ hMem
      have hLower := Nat.div_mul_le_self (base+i) (2^h)
      omega
    have he := hP.unchanged i hI hNone
    rw [List.getElem?_eq_getElem hI, List.getElem?_eq_getElem hI'] at he
    simpa only [List.getElem_take] using Option.some.inj he

theorem BlockPatch.drop {g : Store} {h base : ℕ} {old new : List (Option ℕ)} {fresh kept : Updated}
    (hP : BlockPatch g h base old new fresh) {m : ℕ} (hm : m ≤ old.length) (hk : kept.Sublist fresh)
    (hKept : ∀ i ∈ kept.map Prod.fst, base + m ≤ i * 2 ^ h)
    (hGone : ∀ i ∈ fresh.map Prod.fst, i ∉ kept.map Prod.fst → i * 2 ^ h + 2 ^ h ≤ base+m) :
    BlockPatch g h (base+m) (old.drop m) (new.drop m) kept := by
  refine ⟨by simp [hP.length_eq], hP.ordered.sublist (hk.map _), ?_, ?_, ?_, ?_⟩
  · intro i t h
    have hB := hP.bounds i t (hk.subset h)
    have hL := hKept i (List.mem_map.mpr ⟨(i,t),h,rfl⟩)
    simp only [List.length_drop]
    omega
  · intro i t h
    exact hP.valid i t (hk.subset h)
  · intro i t hi
    have hKe := hKept i (List.mem_map.mpr ⟨(i,t),hi,rfl⟩)
    rw [List.drop_drop, show m + (i * 2 ^ h - (base+m)) = i * 2 ^ h - base by omega]
    exact hP.slices i t (hk.subset hi)
  · intro v hv hAbsent
    have hTotal : m+v < old.length := by simp only [List.length_drop] at hv; omega
    have hAbsent' : (base+(m+v))/2^h ∉ fresh.map Prod.fst := by
      intro hPresent
      have hFar := hGone _ hPresent (by simpa only [Nat.add_assoc] using hAbsent)
      have hUpper := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < (2 : ℕ)))).mp
        (Nat.lt_succ_self ((base+(m+v))/2^h))
      rw [Nat.succ_mul] at hUpper
      omega
    simpa only [List.getElem?_drop] using hP.unchanged (m+v) hTotal hAbsent'

theorem BlockPatch.leadingBlock {g : Store} {h i : ℕ} {t : Tree} {tail cur : List (Option ℕ)}
    {fresh : Updated} {remaining : List ℕ} (hT : Depth h t) (hV : t.Valid g)
    (hP : BlockPatch g h (i*2^h) (t.contents++tail) cur fresh)
    (hOrder : (i :: remaining).Pairwise (· < ·)) (hAllowed : ∀ b ∈ fresh.map Prod.fst, b ∈ i :: remaining) :
    let picked := takeBlock i t fresh
    Depth h picked.1 ∧ picked.1.Valid g ∧ cur.take (2^h) = picked.1.contents ∧
      BlockPatch g h (i*2^h+2^h) tail (cur.drop (2^h)) picked.2 ∧
      ∀ b ∈ picked.2.map Prod.fst, b ∈ remaining := by
  have hLen := hT.contents_length
  have hDrop : (t.contents ++ tail).drop (2^h) = tail := List.drop_left' hLen
  have hBound : 2^h ≤ (t.contents ++ tail).length := by simp [hLen]
  have hBand {j : ℕ} (hij : i < j) : i*2^h + 2^h ≤ j*2^h := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hij)
  have hOld : (t.contents ++ tail).take (2^h) = t.contents := by rw [← hLen, List.take_append_length]
  cases fresh with
  | nil =>
    have hTake := hP.unchanged_prefix hBound (by simp)
    have hTail := hP.drop hBound (kept := []) List.Sublist.slnil (by simp) (by simp)
    rw [hDrop] at hTail
    exact ⟨hT,hV,hTake.symm.trans hOld,hTail,by simp [takeBlock]⟩
  | cons head fresh =>
    obtain ⟨j,u⟩ := head
    by_cases he : j = i
    · subst j
      have hm : (i,u) ∈ (i,u) :: fresh := by simp
      obtain ⟨hU,hD⟩ := hP.valid i u hm
      have hSlice := hP.slices i u hm
      rw [Nat.sub_self,List.drop_zero] at hSlice
      have hAfter : ∀ k ∈ fresh.map Prod.fst, i < k := by
        intro k hk
        exact (List.pairwise_cons.mp (show (i :: fresh.map Prod.fst).Pairwise (· < ·) from hP.ordered)).1 k hk
      have hKept : ∀ k ∈ fresh.map Prod.fst, i*2^h + 2^h ≤ k*2^h := fun k hk => hBand (hAfter k hk)
      have hGone : ∀ k ∈ ((i,u) :: fresh).map Prod.fst, k ∉ fresh.map Prod.fst → k*2^h + 2^h ≤ i*2^h + 2^h := by
        intro k hk hn
        have he := (List.mem_cons.mp hk).resolve_right hn
        simp [he]
      have hTail := hP.drop hBound ((List.Sublist.refl fresh).cons (i,u)) hKept hGone
      rw [hDrop] at hTail
      have hAllowed' : ∀ k ∈ fresh.map Prod.fst, k ∈ remaining := by
        intro k hk
        exact (List.mem_cons.mp (hAllowed k (List.mem_cons_of_mem _ hk))).resolve_left (hAfter k hk).ne'
      simp only [takeBlock]
      exact ⟨hD,hU,hSlice,hTail,hAllowed'⟩
    · have hj : i < j := (List.pairwise_cons.mp hOrder).1 _ ((List.mem_cons.mp
        (hAllowed j (by simp))).resolve_left he)
      have hAfter : ∀ k ∈ ((j,u) :: fresh).map Prod.fst, i < k := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hj
        · exact hj.trans ((List.pairwise_cons.mp (show (j :: fresh.map Prod.fst).Pairwise (· < ·) from hP.ordered)).1 k hk)
      have hFar : ∀ k ∈ ((j,u) :: fresh).map Prod.fst, i*2^h + 2^h ≤ k*2^h := fun k hk => hBand (hAfter k hk)
      have hTake := hP.unchanged_prefix hBound hFar
      have hTail := hP.drop hBound (List.Sublist.refl _) hFar (fun k hk hn => (hn hk).elim)
      rw [hDrop] at hTail
      have hAllowed' : ∀ k ∈ ((j,u) :: fresh).map Prod.fst, k ∈ remaining :=
        fun k hk => (List.mem_cons.mp (hAllowed k hk)).resolve_left (hAfter k hk).ne'
      simp only [takeBlock, if_neg (Ne.symm he)]
      exact ⟨hT,hV,hTake.symm.trans hOld,hTail,hAllowed'⟩

theorem ReturnFrame.of_patch {g : Store} {h base : ℕ} {ps : List Piece} {xs ys : List (Option ℕ)}
    {fresh : Updated} (hC : Contents g (h+1) base ps xs) (hP : BlockPatch g h base xs ys fresh)
    (hSub : ∀ i ∈ fresh.map Prod.fst, i ∈ keys (split (fun _ => true) ps)) : ReturnFrame g h base ps fresh ys := by
  induction hC generalizing fresh ys with
  | nil base =>
    have hN : ys = [] := List.length_eq_zero_iff.mp hP.length_eq.symm
    subst ys
    cases fresh with
    | nil => exact .nil _
    | cons a as => have hFalse := hSub a.1 (by simp); simp [split, keys] at hFalse
  | @gap base a ps pre tail hA hT ih =>
    have hST := contents_split hT
    have hSub' : ∀ i ∈ fresh.map Prod.fst, i ∈ keys (split (fun _ => true) ps) := hSub
    have hStarts : ∀ i ∈ fresh.map Prod.fst, base + pre.length ≤ i * 2 ^ h := by
      intro i hi
      have h := hSub' i hi
      rw [keys_eq_blocks] at h
      obtain ⟨⟨j,t⟩, hm, rfl⟩ := List.mem_map.mp h
      exact (hST.block_bounds hm).1
    have hBound : pre.length ≤ (pre ++ tail).length := by simp
    have hUn := hP.unchanged_prefix hBound hStarts
    rw [List.take_append_length] at hUn
    have hDrop := hP.drop hBound (List.Sublist.refl _) hStarts (fun k hk hn => (hn hk).elim)
    rw [List.drop_append_length] at hDrop
    have hRet := ih hDrop hSub'
    have hChange : pre ++ ys.drop pre.length = ys := by
      calc
        pre ++ ys.drop pre.length = ys.take pre.length ++ ys.drop pre.length :=
          congrArg (· ++ ys.drop pre.length) hUn
        _ = ys := List.take_append_drop pre.length ys
    exact hChange ▸ ReturnFrame.gap hA hRet
  | @block base i t ps tail hBase hD hV hLen hT ih =>
    cases t with
    | leaf a => exact False.elim hD
    | branch w a l r =>
      let rest := keys (split (fun _ => true) ps)
      have hFull : Contents g (h+1) base (.block i (.branch w a l r) :: ps)
          ((l.contents ++ r.contents) ++ tail) := .block hBase hD hV hLen hT
      have hSorted : ((2*i) :: (2*i+1) :: rest).Pairwise (· < ·) := (contents_split hFull).ordered
      have hSub' : ∀ k ∈ fresh.map Prod.fst, k ∈ (2*i) :: (2*i+1) :: rest := hSub
      have hB : base = (2*i)*2^h := by rw [hBase,Nat.pow_succ']; ac_rfl
      have hB' : base + 2^h = (2*i+1)*2^h := by rw [hB,Nat.add_mul, Nat.one_mul]
      have hB'' : base + 2^h + 2^h = base + 2^(h+1) := by rw [Nat.pow_succ,Nat.mul_two,Nat.add_assoc]
      have hP₁ : BlockPatch g h ((2*i)*2^h) (l.contents ++ (r.contents ++ tail)) ys fresh := by
        simpa only [hB, Tree.contents, List.append_assoc] using hP
      obtain ⟨hLD, hLV, hLT, hLP, hLSub⟩ := BlockPatch.leadingBlock hD.2.1 hV.2.1 hP₁ hSorted hSub'
      let lp := halfLeft i l fresh
      have hP₂ : BlockPatch g h ((2*i+1)*2^h) (r.contents ++ tail) (ys.drop (2^h)) lp.2 := by
        rw [Nat.add_mul, Nat.one_mul]
        exact hLP
      obtain ⟨hRD, hRV, hRT, hRP, hRSub⟩ := BlockPatch.leadingBlock hD.2.2 hV.2.2.1 hP₂ hSorted.of_cons hLSub
      let rp := halfRight i l r fresh
      have hP₃ : BlockPatch g h (base+2^(h+1)) tail ((ys.drop (2^h)).drop (2^h)) rp.2 := by
        rw [← hB'', hB']
        exact hRP
      have hRet := ih hP₃ hRSub
      have hFold : (lp.1.contents ++ rp.1.contents) ++ (ys.drop (2^h)).drop (2^h) = ys := by
        change ys.take (2^h) = lp.1.contents at hLT
        change (ys.drop (2^h)).take (2^h) = rp.1.contents at hRT
        rw [← hLT, ← hRT, List.append_assoc, List.take_append_drop, List.take_append_drop]
      exact hFold ▸ ReturnFrame.fork hBase hD.1 hLD hLV hRD hRV hRet

end ConvexLean.QueryAggregates.OfflineGaps
