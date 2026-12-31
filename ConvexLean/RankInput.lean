import ConvexLean.CoordinateCost
import ConvexLean.ProjectionPolygon

/-! A once-sorted view of the input, indexed by horizontal rank. -/

namespace ConvexLean.RankInput

open Cost (Counted)
open scoped List

variable {n : ℕ}

structure Ranked (P : Input n) where
  order : Vector (Fin n) n
  strict : StrictMono (fun i : Fin n => (P.pt (order[i.val]'i.isLt)).1)

def Ranked.origin {P : Input n} (R : Ranked P) (i : Fin n) : Fin n := R.order[i.val]'i.isLt

theorem Ranked.origin_injective {P : Input n} (R : Ranked P) : Function.Injective R.origin :=
  fun _ _ he => R.strict.injective (congrArg (fun v => (P.pt v).1) he)

noncomputable def Ranked.equiv {P : Input n} (R : Ranked P) : Fin n ≃ Fin n :=
  Equiv.ofBijective R.origin ⟨R.origin_injective, Finite.surjective_of_injective R.origin_injective⟩

def Ranked.input {P : Input n} (R : Ranked P) : Input n :=
  ⟨P.pt ∘ R.origin, P.distinct.comp R.origin_injective⟩

theorem Ranked.input_x_injective {P : Input n} (R : Ranked P) : Function.Injective fun v => (R.input.pt v).1 :=
  R.strict.injective

theorem Ranked.ranks {P : Input n} (R : Ranked P) {u v : Fin n}
    (h : (R.input.pt u).1 < (R.input.pt v).1) : u.val < v.val := R.strict.lt_iff_lt.mp h

noncomputable def byHorizontal (P : Input n) (a b : Fin n) : Bool := decide ((P.pt a).1 ≤ (P.pt b).1)

noncomputable def run (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) : Counted (Ranked P) := by
  let sorted := Cost.sort (byHorizontal P) 16 (List.finRange n)
  have hPerm : sorted.out.Perm (List.finRange n) := Cost.sort_perm _ _ _
  have hLength : sorted.out.length = n := by simpa using hPerm.length_eq
  have hn : sorted.out.Nodup := hPerm.nodup_iff.mpr (List.nodup_finRange n)
  have hOrder : sorted.out.Pairwise (fun a b => (P.pt a).1 ≤ (P.pt b).1) := by
    apply (Cost.sort_pairwise (byHorizontal P) 16 (List.finRange n) ?_ ?_).imp
    · simpa [byHorizontal]
    · intro a b c hab hbc
      simpa [byHorizontal] using (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc) : (P.pt a).1 ≤ (P.pt c).1)
    · intro a b
      rcases le_total (P.pt a).1 (P.pt b).1 with h | h <;> simp [byHorizontal, h]
  let order : Vector (Fin n) n := ⟨sorted.out.toArray, by simpa using hLength⟩
  refine ⟨⟨order, ?_⟩, sorted.steps + 12 * n + 8⟩
  intro a b hab
  have ha : a.val < sorted.out.length := by simpa [hLength] using a.isLt
  have hb : b.val < sorted.out.length := by simpa [hLength] using b.isLt
  have hLe := List.pairwise_iff_getElem.mp hOrder a.val b.val ha hb hab
  have hNe := List.pairwise_iff_getElem.mp hn a.val b.val ha hb hab
  change (P.pt (sorted.out.toArray[a.val]'(by simpa using ha))).1 <
    (P.pt (sorted.out.toArray[b.val]'(by simpa using hb))).1
  rw [List.getElem_toArray, List.getElem_toArray]
  exact hLe.lt_of_ne (fun he => hNe (hx he))

theorem run_steps (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) :
    (run P hx).steps ≤ 112 * (n.log2 + 2) * max 1 n + 12 * n + 8 := by
  have h := Cost.sort_steps_log (byHorizontal P) 16 (List.finRange n)
  rw [List.length_finRange] at h
  change (Cost.sort (byHorizontal P) 16 (List.finRange n)).steps ≤
    112 * (n.log2 + 2) * max 1 n at h
  change (Cost.sort (byHorizontal P) 16 (List.finRange n)).steps + 12 * n + 8 ≤ _
  omega

theorem Ranked.points {P : Input n} (R : Ranked P) (s : Finset (Fin n)) :
    pts R.input s = pts P (s.map R.equiv.toEmbedding) := by
  classical
  ext z
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨R.origin i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨i, hi, rfl⟩

theorem Ranked.ccw_back {P : Input n} (R : Ranked P) {vs : List (Fin n)} (h : CCW R.input vs) :
    CCW P (vs.map R.origin) := by
  intro a b c hTri
  obtain ⟨xs, hxs, hxe⟩ := List.sublist_map_iff.mp hTri
  obtain ⟨u, ys, rfl, rfl, hy⟩ := List.map_eq_cons_iff.mp hxe.symm
  obtain ⟨v, zs, rfl, rfl, hz⟩ := List.map_eq_cons_iff.mp hy
  obtain ⟨w, rfl, rfl⟩ := List.map_eq_singleton_iff.mp hz
  exact h u v w hxs

theorem Ranked.optimal_back {P : Input n} (R : Ranked P) {vs : List (Fin n)} (h : Optimal R.input vs) :
    Optimal P (vs.map R.origin) := by
  classical
  have hSet : (vs.map R.origin).toFinset = vs.toFinset.map R.equiv.toEmbedding := by
    ext w
    rw [List.mem_toFinset, List.mem_map, Finset.mem_map]
    simp only [List.mem_toFinset]
    rfl
  refine ⟨h.nodup.map R.origin_injective, R.ccw_back h.order, ?_, ?_⟩
  · rw [hSet, ← R.points]
    exact h.valid
  · intro s hs
    let inverse := s.map R.equiv.symm.toEmbedding
    have he : inverse.map R.equiv.toEmbedding = s := by
      ext w
      simp [inverse, Finset.mem_map, Equiv.apply_symm_apply]
    have hInv : InConvexPosition (pts R.input inverse) := by rw [R.points, he]; exact hs
    have hBest := h.best inverse hInv
    simpa [inverse] using hBest

end ConvexLean.RankInput
