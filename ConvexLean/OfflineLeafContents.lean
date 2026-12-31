import ConvexLean.OfflineContents

/-! The offline leaves have the exact same key-array and arrival semantics
    as an individual segment-tree update or interval query. -/
namespace ConvexLean.QueryAggregates.OfflineGaps

open SegmentQueries (Tree present present_append present_mono slice)

theorem contents_gap {g : Store} {h base : ℕ} {a : Option ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hC : Contents g h base (.gap a :: ps) xs) :
    ∃ pre rest, xs = pre ++ rest ∧ OptionalMatches g (present pre) a ∧ Contents g h (base + pre.length) ps rest := by
  cases hC with
  | gap hA hTail => exact ⟨_,_,rfl,hA,hTail⟩

theorem contents_leaf {g : Store} {base i : ℕ} {a : Option ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hC : Contents g 0 base (.block i (.leaf a) :: ps) xs) :
    ∃ rest, xs = a :: rest ∧ base = i ∧ OptionalMatches g (present [a]) a ∧ Contents g 0 (base+1) ps rest := by
  cases hC with
  | block hB _ hT _ hTail => exact ⟨_, rfl, by simpa using hB, hT, hTail⟩

theorem contents_end {g : Store} {h base : ℕ} {a : Option ℕ} {xs : List (Option ℕ)}
    (hC : Contents g h base [.gap a] xs) : OptionalMatches g (present xs) a := by
  obtain ⟨pre,rest,hEq,hA,hT⟩ := contents_gap hC
  cases hT
  simpa [hEq] using hA

theorem Contents.support {g : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hv : Contents g h base ps xs) {v : ℕ} (hm : v ∈ present xs) : Output g v := by
  induction hv with
  | nil => simp [present] at hm
  | @gap base a ps ys zs ha hT ih =>
    rcases Finset.mem_union.mp (present_append _ _ ▸ hm) with h | h
    · cases a with
      | none => exact (Finset.notMem_empty _ (ha ▸ h)).elim
      | some a => exact ha.outputs_valid v h
    · exact ih h
  | block hb hD hV hL ht ih =>
    rcases Finset.mem_union.mp (present_append _ _ ▸ hm) with h | h
    · exact Tree.Valid.output hV h
    · exact ih h

theorem installLeaf_contents {g : Store} {key : ℕ} {a old b : Option ℕ} {xs : List (Option ℕ)}
    (hg : Forward g) (hC : Contents g 0 0 [.gap a, .block key (.leaf old), .gap b] xs)
    (hU : UniqueOutputs xs) :
    let out := installLeaf g key a b
    Extends g out.out.1 ∧ Forward out.out.1 ∧
      Contents out.out.1 0 0 out.out.2 (xs.set key (some g.size)) ∧ UniqueOutputs (xs.set key (some g.size)) := by
  obtain ⟨pre, mid, he, hA, hM⟩ := contents_gap hC
  obtain ⟨post, hEq, hPre, _, hP⟩ := contents_leaf hM
  simp only [Nat.zero_add] at hPre hM
  have hB := contents_end hP
  have he' : xs = pre ++ old :: post := he.trans (congrArg (pre ++ ·) hEq)
  have hNew : xs.set key (some g.size) = pre ++ some g.size :: post := by
    rw [he', List.set_append_right _ _ hPre.le, ← hPre, Nat.sub_self]
    rfl
  have hD : UniqueOutputs (pre ++ post) := by
    rw [he'] at hU
    exact hU.sublist (((List.Sublist.cons old (List.Sublist.refl post)).append_left pre).filterMap id)
  have hf : Forward (g.push ⟨true,[]⟩) := forward_push (entry := ⟨true,[]⟩) hg (by simp)
  have heG := Extends.push g ⟨true,[]⟩
  have hnA : g.size ∉ pre.filterMap id := by
    intro hm
    have hMem : g.size ∈ present xs := by
      rw [he', present_append]
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr hm)
    exact (Nat.lt_irrefl _ (hC.support hMem).1)
  have hnB : g.size ∉ post.filterMap id := by
    intro hm
    have hs : post.Sublist xs := he'.symm ▸ (List.Sublist.cons old (List.Sublist.refl post)).trans
      (List.sublist_append_right pre (old :: post))
    have hMem := present_mono hs (List.mem_toFinset.mpr hm)
    exact (Nat.lt_irrefl _ (hC.support hMem).1)
  refine ⟨heG, hf, ?_, ?_⟩
  · rw [hNew]
    have hLast : Contents (g.push ⟨true,[]⟩) 0 (0 + pre.length + 2 ^ 0) [.gap b] post := by
      simpa only [List.append_nil] using (Contents.gap (h := 0) (base := 0 + pre.length + 2 ^ 0)
        (hB.extend heG hf) (.nil _))
    have hLeaf : Tree.Valid (g.push ⟨true,[]⟩) (.leaf (some g.size)) := by
      simpa [Tree.Valid, present, OptionalMatches] using matches_fresh_output g hg
    exact .gap (hA.extend heG hf) (.block (by simpa using hPre) trivial hLeaf (by simp [Tree.contents]) hLast)
  · rw [hNew]
    rw [UniqueOutputs, List.filterMap_append, List.nodup_append] at hD
    rw [UniqueOutputs, List.filterMap_append]
    change ((pre.filterMap id) ++ g.size :: (post.filterMap id)).Nodup
    rw [List.nodup_append, List.nodup_cons]
    refine ⟨hD.1, ⟨hnB,hD.2.1⟩, ?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact fun he => hnA (he ▸ hx)
    · exact hD.2.2 x hx y hy

theorem querySingle_contents {g : Store} {i : ℕ} {before a after : Option ℕ} {xs : List (Option ℕ)}
    (hg : Forward g) (hC : Contents g 0 0 [.gap before, .block i (.leaf a), .gap after] xs) :
    ArrivalSound g (present (slice xs i (i+1))) (attachArrival g a) := by
  obtain ⟨pre,mid,hEq,_,hM⟩ := contents_gap hC
  obtain ⟨post,he,hBase,hA,_⟩ := contents_leaf hM
  simp only [Nat.zero_add] at hBase
  have hSlice : slice xs i (i+1) = [a] := by
    rw [hEq, he, ← hBase]
    simp [slice]
  exact hSlice.symm ▸ attachArrival_sound hg hA

theorem queryEndpoints_contents {g : Store} {i j : ℕ} {before a gap b after : Option ℕ} {xs : List (Option ℕ)}
    (hg : Forward g) (hu : UniqueOutputs xs)
    (hC : Contents g 0 0 [.gap before, .block i (.leaf a), .gap gap, .block j (.leaf b), .gap after] xs) :
    ArrivalSound g (present (slice xs i (j+1))) (queryEndpoints g a gap b) := by
  obtain ⟨pre, mid, hxs, _, hM⟩ := contents_gap hC
  obtain ⟨tail, hm, hi, hA, hT⟩ := contents_leaf hM
  obtain ⟨middle, end', ht, hGap, hE⟩ := contents_gap hT
  obtain ⟨post, he, hj, hB, _⟩ := contents_leaf hE
  simp only [Nat.zero_add] at hi hj
  have hWhole : xs = pre ++ ([a] ++ middle ++ [b]) ++ post := by
    rw [hxs, hm, ht, he]
    simp [List.append_assoc]
  have hSize : ([a] ++ middle ++ [b]).length = j+1-i := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hSlice : slice xs i (j+1) = [a] ++ middle ++ [b] := by
    rw [hWhole, List.append_assoc, slice, List.drop_left' hi]
    rw [← hSize, List.take_append_length]
  have hu' : UniqueOutputs ([a] ++ middle ++ [b]) := by
    rw [hWhole, List.append_assoc] at hu
    exact (uniqueOutputs_append (uniqueOutputs_append hu).2.1).1
  obtain ⟨hL, _, hM⟩ := uniqueOutputs_append hu'
  obtain ⟨_, _, hd⟩ := uniqueOutputs_append hL
  have hD : Disjoint (present [a] ∪ present middle) (present [b]) := by
    simpa only [present_append] using hM
  rw [hSlice, present_append, present_append]
  exact (queryEndpoints_sound hg hA hGap hB hd hD).1

end ConvexLean.QueryAggregates.OfflineGaps
