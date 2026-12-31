import ConvexLean.OfflineGaps

/-! Merge the child's sorted key list with the ordered split pieces.
    Each retained key consumes one list entry, so the downward transition
    needs no per-block search or reset of a bitmap. -/
namespace ConvexLean.QueryAggregates.OfflineGaps

open Cost (Counted)

def restrict (wanted : List ℕ) : List Piece → Counted (List Piece × List ℕ)
  | [] => ⟨([], wanted), 4⟩
  | .gap a :: ps =>
    let r := restrict wanted ps
    ⟨(.gap a :: r.out.1, r.out.2), r.steps + 8⟩
  | .block i t :: ps =>
    if wanted.head? = some i then
      let r := restrict wanted.tail ps
      ⟨(.block i t :: r.out.1, r.out.2), r.steps + 16⟩
    else
      let r := restrict wanted ps
      ⟨(.gap t.root :: r.out.1, r.out.2), r.steps + 16⟩

theorem restrict_tracks {g : Store} {ps : List Piece} {A : Finset ℕ}
    (h : Tracks g ps A) (wanted : List ℕ) : Tracks g (restrict wanted ps).out.1 A := by
  induction h generalizing wanted with
  | nil => exact .nil
  | @cons p ps A B hp ht hd ih =>
    cases p with
    | gap a => exact .cons hp (ih wanted) hd
    | block i t =>
      have hG : (Piece.gap t.root).Valid g A := hp.2.symm ▸ hp.1.matches
      by_cases hn : wanted.head? = some i
      · simpa only [restrict, ite_eq_left hn] using (Tracks.cons hp (ih wanted.tail) hd)
      · simpa only [restrict, ite_eq_right hn] using (Tracks.cons hG (ih wanted) hd)

theorem restrict_steps (wanted : List ℕ) (ps : List Piece) :
    (restrict wanted ps).steps ≤ 16 * ps.length + 4 := by
  induction ps generalizing wanted with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | gap a => have h := ih wanted; simp only [restrict, List.length_cons]; omega
    | block i t =>
      by_cases hn : wanted.head? = some i
      · have h := ih wanted.tail; simp only [restrict, ite_eq_left hn, List.length_cons]; omega
      · have h := ih wanted; simp only [restrict, ite_eq_right hn, List.length_cons]; omega

theorem restrict_keys {wanted : List ℕ} {ps : List Piece}
    (hp : (keys ps).Pairwise (· < ·)) (hw : wanted.Pairwise (· < ·)) (hSub : ∀ i ∈ wanted, i ∈ keys ps) :
    keys (restrict wanted ps).out.1 = wanted ∧ (restrict wanted ps).out.2 = [] := by
  induction ps generalizing wanted with
  | nil =>
    cases wanted with
    | nil => exact ⟨rfl, rfl⟩
    | cons i is => have h := hSub i (by simp); simp [keys] at h
  | cons p ps ih =>
    cases p with
    | gap a => exact ih hp hw hSub
    | block i t =>
      have hp' : (i :: keys ps).Pairwise (· < ·) := hp
      cases wanted with
      | nil =>
        obtain ⟨hKeys, hDone⟩ := ih hp'.of_cons (wanted := []) List.Pairwise.nil (fun _ h => nomatch h)
        simpa [restrict, keys] using And.intro hKeys hDone
      | cons j js =>
        by_cases he : j = i
        · subst j
          have hSub' : ∀ k ∈ js, k ∈ keys ps := by
            intro k hk
            exact (List.mem_cons.mp (hSub k (List.mem_cons_of_mem _ hk))).resolve_left
              ((List.pairwise_cons.mp hw).1 k hk).ne'
          obtain ⟨hKeys, hDone⟩ := ih hp'.of_cons hw.of_cons hSub'
          simp [restrict, keys, hKeys, hDone]
        · have hj : j ∈ keys ps := (List.mem_cons.mp (hSub j (by simp))).resolve_left he
          have hIJ := (List.pairwise_cons.mp hp').1 j hj
          have hSub' : ∀ k ∈ j :: js, k ∈ keys ps := by
            intro k hk
            apply (List.mem_cons.mp (hSub k hk)).resolve_left
            intro hi
            subst k
            rcases List.mem_cons.mp hk with h | h
            · exact he h.symm
            · exact hIJ.not_gt ((List.pairwise_cons.mp hw).1 i h)
          obtain ⟨hKeys, hDone⟩ := ih hp'.of_cons hw hSub'
          simp [restrict, keys, he, hKeys, hDone]

def refineListed (g : Store) (wanted : List ℕ) (ps : List Piece) : GapAnswer :=
  let all := split (fun _ => true) ps
  let retained := restrict wanted all
  let r := coalesce g none retained.out.1
  ⟨r.out, 18 * ps.length + retained.steps + r.steps⟩

theorem refineListed_tracks {g : Store} {ps : List Piece} {A : Finset ℕ}
    (hg : Forward g) (ht : Tracks g ps A) (wanted : List ℕ)
    (hp : (keys (split (fun _ => true) ps)).Pairwise (· < ·)) (hw : wanted.Pairwise (· < ·))
    (hSub : ∀ i ∈ wanted, i ∈ keys (split (fun _ => true) ps)) :
    let ans := refineListed g wanted ps
    Extends g ans.out.1 ∧ Forward ans.out.1 ∧ Tracks ans.out.1 ans.out.2 A ∧ keys ans.out.2 = wanted := by
  have hKeep := restrict_tracks (split_tracks ht (fun _ => true)) wanted
  obtain ⟨he, hf, hTracks⟩ := coalesce_sound (A := ∅) hg (pending := none) rfl hKeep (by simp)
  have hKey := (coalesce_keys g none _).trans (restrict_keys hp hw hSub).1
  exact ⟨he, hf, by simpa only [refineListed, Finset.empty_union] using hTracks, hKey⟩

theorem restrict_length (wanted : List ℕ) (ps : List Piece) :
    (restrict wanted ps).out.1.length = ps.length := by
  induction ps generalizing wanted with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | gap a => simp only [restrict, List.length_cons, ih]
    | block i t => by_cases hn : wanted.head? = some i <;> simp [restrict, hn, ih]

theorem refineListed_steps (g : Store) (wanted : List ℕ) (ps : List Piece) :
    (refineListed g wanted ps).steps ≤ 82 * ps.length + 8 := by
  let all := split (fun _ => true) ps
  have ha : all.length ≤ 2 * ps.length := split_length _ _
  have hr := restrict_steps wanted all
  have hc := coalesce_steps g none (restrict wanted all).out.1
  rw [restrict_length] at hc
  change 18 * ps.length + (restrict wanted all).steps + (coalesce g none (restrict wanted all).out.1).steps ≤ _
  omega

theorem restrict_key_count (wanted : List ℕ) (ps : List Piece) :
    (keys (restrict wanted ps).out.1).length ≤ wanted.length := by
  induction ps generalizing wanted with
  | nil => simp [restrict, keys]
  | cons p ps ih =>
    cases p with
    | gap a => exact ih wanted
    | block i t =>
      cases wanted with
      | nil => simpa [restrict, keys] using ih []
      | cons j js =>
        by_cases he : j = i
        · simpa [restrict, he, keys] using Nat.succ_le_succ (ih js)
        · have h := ih (j :: js)
          simpa [restrict, he, keys] using h

theorem coalesce_length (g : Store) (pending : Option ℕ) (ps : List Piece) :
    (coalesce g pending ps).out.2.length = 2 * (keys ps).length + 1 := by
  induction ps generalizing g pending with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | gap a => exact ih _ _
    | block i t => simp only [coalesce, keys, List.length_cons, ih, Nat.mul_succ]

theorem refineListed_length_le (g : Store) (wanted : List ℕ) (ps : List Piece) :
    (refineListed g wanted ps).out.2.length ≤ 2 * wanted.length + 1 := by
  simp only [refineListed, coalesce_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (restrict_key_count _ _)) 1

end ConvexLean.QueryAggregates.OfflineGaps
