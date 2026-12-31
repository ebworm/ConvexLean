import ConvexLean.CliqueChoices
import ConvexLean.RaySearch
import ConvexLean.Cost

/-! The slope-ordered forward choices for an ordinary anchored polygon. -/

namespace ConvexLean.OrdinarySuffix

open CliquePrefix.SuffixList (Route route_iff unique_exit)
open RaySearch (Terrain)

noncomputable section

variable {A : Type*}

def entry (key : A → ℝ) (incoming : ℝ) : List A → ℕ
  | [] => 0
  | x :: xs => if key x ≤ incoming then (entry key incoming xs) + 1 else 0

theorem drop_entry (key : A → ℝ) (incoming : ℝ) (xs : List A)
    (hSorted : xs.Pairwise (fun x y => key x ≤ key y)) :
    xs.drop (entry key incoming xs) = xs.filter (fun x => decide (incoming < key x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    by_cases h : key x ≤ incoming
    · simp [entry, h, not_lt_of_ge h, ih hTail]
    · have hx := lt_of_not_ge h
      have hxs : xs.filter (fun x => decide (incoming < key x)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        exact decide_eq_true (hx.trans_le (hHead y hy))
      simp [entry, h, hx, hxs]

theorem route_spec (key : A → ℝ) (incoming : ℝ) (xs : List A) (x : A)
    (hSorted : xs.Pairwise (fun a b => key a ≤ key b)) (hNo : xs.Nodup) :
    (x ∈ xs ∧ incoming < key x) ↔
      ∃! i : Fin xs.length, xs[i.val]'i.isLt = x ∧
        ∃! path, Route xs.length (entry key incoming xs) i.val path := by
  constructor
  · rintro ⟨hMem, hSlope⟩
    have hIn : x ∈ xs.drop (entry key incoming xs) := by
      rw [drop_entry key incoming xs hSorted]
      exact List.mem_filter.mpr ⟨hMem, decide_eq_true hSlope⟩
    obtain ⟨j, hj, hGet⟩ := List.mem_iff_getElem.mp hIn
    have hi : entry key incoming xs + j < xs.length := by
      rw [List.length_drop] at hj
      omega
    let i : Fin xs.length := ⟨entry key incoming xs + j, hi⟩
    have hRead : xs[i.val]'i.isLt = x := by
      simpa only [i, List.getElem_drop, Nat.add_comm] using hGet
    refine ⟨i, ⟨hRead, unique_exit (by dsimp [i]; omega) hi⟩, ?_⟩
    intro q hq
    have he : xs[q.val]'q.isLt = xs[i.val]'i.isLt := hq.1.trans hRead.symm
    apply Fin.ext
    rcases lt_trichotomy q.val i.val with hlt | heq | hgt
    · exact ((List.pairwise_iff_getElem.mp hNo _ _ q.isLt i.isLt hlt) he).elim
    · exact heq
    · exact ((List.pairwise_iff_getElem.mp hNo _ _ i.isLt q.isLt hgt) he.symm).elim
  · rintro ⟨i, ⟨hi, path, hp, _⟩, _⟩
    have hI := (route_iff.mp hp).1
    let j := i.val - entry key incoming xs
    have hj : j < (xs.drop (entry key incoming xs)).length := by
      rw [List.length_drop]
      have := i.isLt
      unfold j
      omega
    have hEq : entry key incoming xs + j = i.val := by unfold j; omega
    have hFound : x ∈ xs.drop (entry key incoming xs) := by
      apply List.mem_iff_getElem.mpr ⟨j, hj, ?_⟩
      simpa only [List.getElem_drop, hEq, Nat.add_comm] using hi
    rw [drop_entry key incoming xs hSorted] at hFound
    simpa using List.mem_filter.mp hFound

def bySlope {n : ℕ} (T : Terrain (Fin n)) (u a b : Fin n) : Bool :=
  decide (slope (T.pt u) (T.pt a) ≤ slope (T.pt u) (T.pt b))

def outgoing {n : ℕ} (T : Terrain (Fin n)) (u : Fin n) : List (Fin n) :=
  (Cost.sort (bySlope T u) 8 ((List.finRange n).filter fun v => decide (u < v))).out

theorem outgoing_spec {n : ℕ} (T : Terrain (Fin n)) (u : Fin n) :
    (∀ v, v ∈ outgoing T u ↔ u < v) ∧
    (outgoing T u).Pairwise (fun a b => slope (T.pt u) (T.pt a) ≤ slope (T.pt u) (T.pt b)) ∧
      (outgoing T u).Nodup ∧ (outgoing T u).length ≤ n := by
  let xs := (List.finRange n).filter fun v => decide (u < v)
  have hPerm : (outgoing T u).Perm xs := Cost.sort_perm _ _ _
  refine ⟨fun v => by rw [hPerm.mem_iff]; simp [xs], ?_,
    hPerm.nodup_iff.mpr ((List.nodup_finRange n).sublist List.filter_sublist), ?_⟩
  · refine (Cost.sort_pairwise (bySlope T u) 8 xs ?_ ?_).imp (fun h => of_decide_eq_true h)
    · intro a b c ha hb
      exact decide_eq_true ((of_decide_eq_true ha).trans (of_decide_eq_true hb))
    · intro a b
      rcases le_total (slope (T.pt u) (T.pt a)) (slope (T.pt u) (T.pt b)) with h | h <;> simp [bySlope, h]
  · calc
      _ = xs.length := hPerm.length_eq
      _ ≤ (List.finRange n).length := List.filter_sublist.length_le
      _ = n := List.length_finRange

end
end ConvexLean.OrdinarySuffix
