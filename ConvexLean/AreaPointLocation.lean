import ConvexLean.AreaPerturbation
import ConvexLean.AreaLocationBackend
import ConvexLean.ProjectionTriangle
import Mathlib.Analysis.Convex.Topology

/-! Measured point-location descent in a triangulation hierarchy. Geometric
    construction certificates are separate from the query program. -/

noncomputable section

namespace ConvexLean.AreaPointLocation

open AreaEnvelope (drift FirstPositive)
open Cost (Counted)
open Projection (triangle mem_triangle_iff mem_interior_triangle_iff)
open scoped Topology

structure Triangle where
  a : Point
  b : Point
  c : Point
  positive : 0 < orient a b c

def Triangle.closed (T : Triangle) : Set Point := triangle T.a T.b T.c

def positiveSign (a b q : Point) : Prop :=
  FirstPositive (orient a b q) (a.2-b.2) (b.1-a.1)

def positiveBool (a b q : Point) : Bool :=
  let v := orient a b q
  if 0 < v then true
  else if v = 0 then
    let d := a.2-b.2
    if 0 < d then true else if d = 0 then decide (0 < b.1-a.1) else false
  else false

theorem positiveBool_spec (a b q : Point) : positiveBool a b q = true ↔ positiveSign a b q := by
  unfold positiveBool positiveSign FirstPositive
  by_cases h : 0 < orient a b q
  · simp [h]
  · by_cases hz : orient a b q = 0
    · by_cases ho : 0 < a.2-b.2
      · simp [hz,ho]
      · by_cases hz' : a.2-b.2 = 0 <;> simp [hz,ho,hz']
    · simp [h,hz]

def Triangle.Symbolic (T : Triangle) (q : Point) : Prop :=
  positiveSign T.a T.b q ∧ positiveSign T.b T.c q ∧ positiveSign T.c T.a q

def Triangle.accept (T : Triangle) (q : Point) : Bool :=
  positiveBool T.a T.b q && positiveBool T.b T.c q && positiveBool T.c T.a q

theorem Triangle.accept_spec (T : Triangle) (q : Point) : T.accept q = true ↔ T.Symbolic q := by
  simp [Triangle.accept,Triangle.Symbolic,positiveBool_spec,and_assoc]

private theorem orient_self_left (a b : Point) : orient a a b = 0 := by simp [orient]
private theorem orient_self_right (a b : Point) : orient a b a = 0 := by simp [orient]
private theorem orient_self_end (a b : Point) : orient a b b = 0 := by unfold orient; ring

theorem Triangle.ne_ab (T : Triangle) : T.a ≠ T.b := by
  intro he
  have h := T.positive
  rw [he,orient_self_left] at h
  exact (lt_irrefl _ h)

theorem Triangle.ne_bc (T : Triangle) : T.b ≠ T.c := by
  intro he
  have h := T.positive
  rw [he,orient_self_end] at h
  exact (lt_irrefl _ h)

theorem Triangle.ne_ca (T : Triangle) : T.c ≠ T.a := by
  intro he
  have h := T.positive
  rw [he,orient_self_right] at h
  exact (lt_irrefl _ h)

private theorem positive_or_neg {u v w : ℝ} (hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    FirstPositive u v w ∨ FirstPositive (-u) (-v) (-w) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · exact Or.inr (Or.inl (neg_pos.mpr hu))
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · exact Or.inr (Or.inr ⟨neg_zero,Or.inl (neg_pos.mpr hv)⟩)
    · rcases lt_trichotomy w 0 with hw | rfl | hw
      · exact Or.inr (Or.inr ⟨neg_zero,Or.inr ⟨neg_zero,neg_pos.mpr hw⟩⟩)
      · exact (hne.elim (fun h => h rfl) (fun h => h.elim (fun e => e rfl) (fun e => e rfl))).elim
      · exact Or.inl (Or.inr ⟨rfl,Or.inr ⟨rfl,hw⟩⟩)
    · exact Or.inl (Or.inr ⟨rfl,Or.inl hv⟩)
  · exact Or.inl (Or.inl hu)

private theorem opposite_or (a b q : Point) (hab : a ≠ b) :
    positiveSign a b q ∨ positiveSign b a q := by
  have hn : orient a b q ≠ 0 ∨ a.2-b.2 ≠ 0 ∨ b.1-a.1 ≠ 0 := by
    by_contra! h
    exact hab (Prod.ext (sub_eq_zero.mp h.2.2).symm (sub_eq_zero.mp h.2.1))
  unfold positiveSign
  rw [orient_swap b a,show b.2-a.2 = -(a.2-b.2) by ring,
    show a.1-b.1 = -(b.1-a.1) by ring]
  exact positive_or_neg hn

theorem line_eventually (a b q : Point) (hab : a ≠ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      ((0 < orient a b (drift q t)) ↔ positiveSign a b q) ∧ orient a b (drift q t) ≠ 0 := by
  obtain ⟨dp,hp,hPos⟩ := AreaEnvelope.symbolic_orientation a b q hab
  obtain ⟨dn,hn,hNeg⟩ := AreaEnvelope.symbolic_orientation b a q hab.symm
  refine ⟨min dp dn,lt_min hp hn,?_⟩
  intro t ht hSmall
  have hP := hPos t ht (hSmall.trans_le (min_le_left _ _))
  have hN := hNeg t ht (hSmall.trans_le (min_le_right _ _))
  refine ⟨hP,?_⟩
  rcases opposite_or a b q hab with h | h
  · exact ((hP.mpr h).ne')
  · have he := hN.mpr h
    rw [orient_swap b a] at he
    exact (neg_pos.mp he).ne

theorem Triangle.eventually (T : Triangle) (q : Point) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      ((drift q t ∈ T.closed) ↔ T.Symbolic q) ∧
        ((drift q t ∈ interior T.closed) ↔ T.Symbolic q) := by
  obtain ⟨da,ha,hA⟩ := line_eventually T.a T.b q T.ne_ab
  obtain ⟨db,hb,hB⟩ := line_eventually T.b T.c q T.ne_bc
  obtain ⟨dc,hc,hC⟩ := line_eventually T.c T.a q T.ne_ca
  refine ⟨min da (min db dc),lt_min ha (lt_min hb hc),?_⟩
  intro t ht hs
  obtain ⟨ha',haNe⟩ := hA t ht (hs.trans_le (min_le_left _ _))
  obtain ⟨hb',hbNe⟩ := hB t ht (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hc',hcNe⟩ := hC t ht (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hClosed : drift q t ∈ T.closed ↔ T.Symbolic q := by
    rw [Triangle.closed,mem_triangle_iff T.positive,Triangle.Symbolic,← ha',← hb',← hc']
    exact and_congr (le_iff_lt_or_eq.trans (or_iff_left haNe.symm))
      (and_congr (le_iff_lt_or_eq.trans (or_iff_left hbNe.symm))
        (le_iff_lt_or_eq.trans (or_iff_left hcNe.symm)))
  have hInterior : drift q t ∈ interior T.closed ↔ T.Symbolic q := by
    rw [Triangle.closed,mem_interior_triangle_iff T.positive,Triangle.Symbolic,ha',hb',hc']
  exact ⟨hClosed,hInterior⟩

theorem Triangle.symbolic_closed {T : Triangle} {q : Point} (h : T.Symbolic q) : q ∈ T.closed := by
  have nonneg {a b c : ℝ} (hp : FirstPositive a b c) : 0 ≤ a :=
    hp.elim (fun hPos => hPos.le) (fun he => le_of_eq he.1.symm)
  rw [Triangle.closed,mem_triangle_iff T.positive]
  exact ⟨nonneg h.1,nonneg h.2.1,nonneg h.2.2⟩

theorem Triangle.interior_nonempty (T : Triangle) : (interior T.closed).Nonempty := by
  let p : Point := ((T.a.1+T.b.1+T.c.1)/3,(T.a.2+T.b.2+T.c.2)/3)
  have ha : orient T.a T.b p = orient T.a T.b T.c/3 := by unfold orient; dsimp [p]; ring
  have hb : orient T.b T.c p = orient T.b T.c T.a/3 := by unfold orient; dsimp [p]; ring
  have hc : orient T.c T.a p = orient T.c T.a T.b/3 := by unfold orient; dsimp [p]; ring
  refine ⟨p,(mem_interior_triangle_iff T.positive).mpr ?_⟩
  rw [ha,hb,hc,← orient_cycle T.b T.c T.a,← orient_cycle T.a T.b T.c]
  exact ⟨div_pos T.positive (by norm_num),div_pos T.positive (by norm_num),div_pos T.positive (by norm_num)⟩

theorem Triangle.mem_closure_interior {T : Triangle} {p : Point} (hp : p ∈ T.closed) :
    p ∈ closure (interior T.closed) := by
  have hC : Convex ℝ T.closed := convex_convexHull _ _
  rw [hC.closure_interior_eq_closure_of_nonempty_interior T.interior_nonempty]
  exact subset_closure hp

def Triangle.Overlaps (T U : Triangle) : Prop :=
  ∃ q, q ∈ interior T.closed ∧ q ∈ interior U.closed

theorem Triangle.symbolic_overlap {T U : Triangle} {q : Point} (ht : T.Symbolic q) (hu : U.Symbolic q) :
    T.Overlaps U := by
  obtain ⟨a,ha,hT⟩ := T.eventually q
  obtain ⟨b,hb,hU⟩ := U.eventually q
  let r := min a b / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  have hs : r < min a b := half_lt_self (lt_min ha hb)
  exact ⟨drift q r, (hT r hr (hs.trans_le (min_le_left _ _))).2.mpr ht,
    (hU r hr (hs.trans_le (min_le_right _ _))).2.mpr hu⟩

private theorem eventually_in_region {R : Set Point} {q : Point} (hq : q ∈ interior R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → drift q t ∈ R := by
  have hC : Continuous (drift q) := by unfold drift; fun_prop
  have hOpen : IsOpen (drift q ⁻¹' interior R) := isOpen_interior.preimage hC
  have h0 : (0 : ℝ) ∈ drift q ⁻¹' interior R := by simpa [drift] using hq
  obtain ⟨δ,hδ,hB⟩ := Metric.isOpen_iff.mp hOpen 0 h0
  refine ⟨δ,hδ,?_⟩
  intro t ht hs
  have htB : t ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball,Real.dist_0_eq_abs,abs_of_pos ht] using hs
  exact interior_subset (hB htB)

variable {α : Type*}

structure Node (α : Type*) where
  triangle : Triangle
  label : α
  children : List ℕ

private theorem eventually_for_list (q : Point) (xs : List (Node α)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ a ∈ xs,
      ((drift q t ∈ a.triangle.closed) ↔ a.triangle.Symbolic q) := by
  induction xs with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons a xs ih =>
    obtain ⟨r,hr,hR⟩ := a.triangle.eventually q
    obtain ⟨s,hs,hS⟩ := ih
    refine ⟨min r s,lt_min hr hs,?_⟩
    intro t ht hSmall b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hR t ht (hSmall.trans_le (min_le_left _ _))).1
    · exact hS t ht (hSmall.trans_le (min_le_right _ _)) b hb

/-- Each level covers the search region, with disjoint open triangle interiors. -/
structure Mesh (R : Set Point) (row : Array (Node α)) : Prop where
  cover : ∀ q ∈ R, ∃ (i : ℕ) (c : Node α), row[i]? = some c ∧ q ∈ c.triangle.closed
  separated : ∀ {i j : ℕ} {a b : Node α}, row[i]? = some a → row[j]? = some b →
    a.triangle.Overlaps b.triangle → i = j

theorem Mesh.symbolic_exists {R : Set Point} {row : Array (Node α)} (M : Mesh R row)
    {q : Point} (hq : q ∈ interior R) : ∃ (i : ℕ) (c : Node α), row[i]? = some c ∧ c.triangle.Symbolic q := by
  obtain ⟨da,ha,hA⟩ := eventually_in_region hq
  obtain ⟨db,hb,hB⟩ := eventually_for_list q row.toList
  let t := min da db / 2
  have ht : 0 < t := half_pos (lt_min ha hb)
  have hs : t < min da db := half_lt_self (lt_min ha hb)
  obtain ⟨i,c,hi,hc⟩ := M.cover (drift q t) (hA t ht (hs.trans_le (min_le_left _ _)))
  have hm : c ∈ row.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)
  exact ⟨i,c,hi,(hB t ht (hs.trans_le (min_le_right _ _)) c hm).mp hc⟩

theorem Mesh.symbolic_unique {R : Set Point} {row : Array (Node α)} (M : Mesh R row)
    {q : Point} {i j : ℕ} {a b : Node α} (hi : row[i]? = some a) (hj : row[j]? = some b)
    (ha : a.triangle.Symbolic q) (hb : b.triangle.Symbolic q) : i = j :=
  M.separated hi hj (Triangle.symbolic_overlap ha hb)

/-- Successor pointers include every finer triangle with intersecting open
    interior. A local retriangulation may keep all the triangles in its cavity. -/
structure Links (coarse fine : Array (Node α)) : Prop where
  inRange : ∀ {i j : ℕ} {a : Node α}, coarse[i]? = some a → j ∈ a.children → j < fine.size
  complete : ∀ {i j : ℕ} {a b : Node α}, coarse[i]? = some a → fine[j]? = some b →
    a.triangle.Overlaps b.triangle → j ∈ a.children

/-- Each new triangle stays in the union of the old triangles of its
    cavity. For an unchanged triangle the cavity is a singleton. -/
def CavityCover (coarse fine : Array (Node α)) : Prop :=
  ∀ {i : ℕ} {a : Node α}, coarse[i]? = some a → ∀ q ∈ a.triangle.closed,
    ∃ j ∈ a.children, ∃ b : Node α, fine[j]? = some b ∧ q ∈ b.triangle.closed

theorem Links.of_cavity {R : Set Point} {coarse fine : Array (Node α)} (M : Mesh R fine)
    (hRange : ∀ {i j : ℕ} {a : Node α}, coarse[i]? = some a → j ∈ a.children → j < fine.size)
    (hCover : CavityCover coarse fine) : Links coarse fine := by
  refine ⟨hRange,?_⟩
  rintro i j a b ha hb ⟨q,hqa,hqb⟩
  obtain ⟨k,hk,c,hC,hqc⟩ := hCover ha q (interior_subset hqa)
  obtain ⟨p,hpb,hpc⟩ := mem_closure_iff_nhds.mp (Triangle.mem_closure_interior hqc) _
    (isOpen_interior.mem_nhds hqb)
  have he := M.separated hb hC ⟨p,hpb,hpc⟩
  exact he.symm ▸ hk

inductive Verified (R : Set Point) : Array (Node α) → List (Array (Node α)) → Prop
  | bottom {last} : Mesh R last → Verified R last []
  | more {row next rest} : Mesh R row → Links row next → Verified R next rest →
      Verified R row (next :: rest)

theorem Verified.mesh {R : Set Point} {row : Array (Node α)} {rest : List (Array (Node α))}
    (h : Verified R row rest) : Mesh R row := by cases h <;> assumption

def probe (q : Point) (row : Array (Node α)) : List ℕ → Counted (Option (ℕ × Node α))
  | [] => ⟨none,4⟩
  | i :: is =>
    match row[i]? with
    | none => let next := probe q row is; ⟨next.out,next.steps+12⟩
    | some a =>
      if a.triangle.accept q then ⟨some (i,a),80⟩ else
        let next := probe q row is
        ⟨next.out,next.steps+80⟩

theorem probe_steps (q : Point) (row : Array (Node α)) (ids : List ℕ) :
    (probe q row ids).steps ≤ 80*ids.length+4 := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    cases h : row[i]? with
    | none => simp only [probe,h,List.length_cons,Nat.mul_succ]; omega
    | some a =>
      cases hb : a.triangle.accept q <;>
        simp [probe,h,hb,List.length_cons,Nat.mul_succ];
        omega

theorem probe_sound (q : Point) (row : Array (Node α)) (ids : List ℕ) {i : ℕ} {a : Node α}
    (h : (probe q row ids).out = some (i,a)) :
    i ∈ ids ∧ row[i]? = some a ∧ a.triangle.Symbolic q := by
  induction ids with
  | nil => simp [probe] at h
  | cons j js ih =>
    cases hj : row[j]? with
    | none =>
      obtain ⟨hi,hIdx,hSym⟩ := ih (by simpa [probe,hj] using h)
      exact ⟨List.mem_cons_of_mem j hi,hIdx,hSym⟩
    | some b =>
      by_cases hb : b.triangle.accept q = true
      · have he : (j,b) = (i,a) := by
          simpa [probe,hj,hb] using h
        have hSym := (Triangle.accept_spec b.triangle q).mp hb
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨List.mem_cons_self,hj,hSym⟩
      · obtain ⟨hi,hIdx,hSym⟩ := ih (by simpa [probe,hj,hb] using h)
        exact ⟨List.mem_cons_of_mem j hi,hIdx,hSym⟩

theorem probe_exists (q : Point) (row : Array (Node α)) (ids : List ℕ)
    (h : ∃ i ∈ ids, ∃ a, row[i]? = some a ∧ a.triangle.Symbolic q) :
    ∃ i a, (probe q row ids).out = some (i,a) := by
  induction ids with
  | nil => simp at h
  | cons j js ih =>
    obtain ⟨i,hi,a,hIdx,hSym⟩ := h
    cases hj : row[j]? with
    | none =>
      have hTail : i ∈ js := by
        rcases List.mem_cons.mp hi with rfl | hi
        · rw [hj] at hIdx
          cases hIdx
        · exact hi
      obtain ⟨k,b,hB⟩ := ih ⟨i,hTail,a,hIdx,hSym⟩
      exact ⟨k,b,by simpa [probe,hj] using hB⟩
    | some b =>
      by_cases hb : b.triangle.accept q = true
      · exact ⟨j,b,by simp [probe,hj,hb]⟩
      · have hTail : i ∈ js := by
          rcases List.mem_cons.mp hi with rfl | hi
          · have he := Option.some.inj (hj.symm.trans hIdx)
            subst a
            exact (hb ((Triangle.accept_spec b.triangle q).mpr hSym)).elim
          · exact hi
        obtain ⟨k,c,hC⟩ := ih ⟨i,hTail,a,hIdx,hSym⟩
        exact ⟨k,c,by simpa [probe,hj,hb] using hC⟩

def finest (row : Array (Node α)) : List (Array (Node α)) → Array (Node α)
  | [] => row
  | next :: rest => finest next rest

def descend (q : Point) (row : Array (Node α)) (ids : List ℕ) :
    List (Array (Node α)) → Counted (Option (ℕ × Node α))
  | [] => let step := probe q row ids; ⟨step.out,step.steps+8⟩
  | next :: rest =>
    let step := probe q row ids
    match step.out with
    | none => ⟨none,step.steps+8⟩
    | some (_,a) =>
      let result := descend q next a.children rest
      ⟨result.out,step.steps+result.steps+8⟩

theorem descend_verified {R : Set Point} {q : Point} (hq : q ∈ interior R)
    {row : Array (Node α)} {rest : List (Array (Node α))} (hV : Verified R row rest) (ids : List ℕ)
    (hRoot : ∃ i ∈ ids, ∃ a, row[i]? = some a ∧ a.triangle.Symbolic q) :
    ∃ j a, (descend q row ids rest).out = some (j,a) ∧
      (finest row rest)[j]? = some a ∧ a.triangle.Symbolic q := by
  induction hV generalizing ids with
  | bottom M =>
    obtain ⟨j,a,he⟩ := probe_exists q _ ids hRoot
    obtain ⟨_,hSlot,hSym⟩ := probe_sound q _ ids he
    exact ⟨j,a,he,hSlot,hSym⟩
  | @more row next rest M L V ih =>
    obtain ⟨i,a,he⟩ := probe_exists q row ids hRoot
    obtain ⟨_,hSlot,hSym⟩ := probe_sound q row ids he
    obtain ⟨k,b,hB,hBSym⟩ := V.mesh.symbolic_exists hq
    have hLink := L.complete hSlot hB (Triangle.symbolic_overlap hSym hBSym)
    obtain ⟨j,c,hOut,hFind,hCSym⟩ := ih a.children ⟨k,hLink,b,hB,hBSym⟩
    exact ⟨j,c,by simpa only [descend,he] using hOut,hFind,hCSym⟩

structure Hierarchy (α : Type*) where
  root : Array (Node α)
  rest : List (Array (Node α))

def Hierarchy.last (T : Hierarchy α) : Array (Node α) := finest T.root T.rest

def Hierarchy.locate (T : Hierarchy α) (q : Point) : Counted (Option (ℕ × Node α)) :=
  let answer := descend q T.root (List.range T.root.size) T.rest
  ⟨answer.out,answer.steps+8*T.root.size+8⟩

theorem Hierarchy.locate_verified (T : Hierarchy α) {R : Set Point}
    (hV : Verified R T.root T.rest) {q : Point} (hq : q ∈ interior R) :
    ∃ i a, (T.locate q).out = some (i,a) ∧ T.last[i]? = some a ∧
      a.triangle.Symbolic q ∧ q ∈ a.triangle.closed := by
  obtain ⟨j,c,hSlot,hSym⟩ := hV.mesh.symbolic_exists hq
  have hj : j ∈ List.range T.root.size :=
    List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hSlot).1
  obtain ⟨i,a,hOut,hFind,ha⟩ := descend_verified hq hV _ ⟨j,hj,c,hSlot,hSym⟩
  exact ⟨i,a,hOut,hFind,ha,Triangle.symbolic_closed ha⟩

def BoundedChildren (fan : ℕ) (rows : List (Array (Node α))) : Prop :=
  ∀ row ∈ rows, ∀ a ∈ row, a.children.length ≤ fan

theorem descend_steps (q : Point) (row : Array (Node α)) (ids : List ℕ)
    (rest : List (Array (Node α))) {fan : ℕ} (hIds : ids.length ≤ fan)
    (hRows : BoundedChildren fan (row :: rest)) :
    (descend q row ids rest).steps ≤ (80*fan+12)*(rest.length+1) := by
  induction rest generalizing row ids with
  | nil =>
    have h := (probe_steps q row ids).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hIds) 4)
    simp only [descend,List.length_nil,Nat.zero_add,Nat.mul_one]
    omega
  | cons next rest ih =>
    have h := (probe_steps q row ids).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hIds) 4)
    cases he : (probe q row ids).out with
    | none =>
      simp only [descend,he,List.length_cons,Nat.mul_succ]
      omega
    | some ia =>
      obtain ⟨i,a⟩ := ia
      obtain ⟨_,hSlot,_⟩ := probe_sound q row ids he
      have hf : a.children.length ≤ fan := hRows row List.mem_cons_self a (Array.mem_of_getElem? hSlot)
      have hTail : BoundedChildren fan (next :: rest) :=
        fun b hb c hc => hRows b (List.mem_cons_of_mem row hb) c hc
      have hl := ih next a.children hf hTail
      simp only [descend,he,List.length_cons]
      rw [show (80*fan+12)*(rest.length+1+1) =
        (80*fan+12)*(rest.length+1)+(80*fan+12) by ring]
      omega

structure QueryBounds (T : Hierarchy α) (a fan depthFactor : ℕ) : Prop where
  roots : T.root.size ≤ fan
  children : BoundedChildren fan (T.root :: T.rest)
  depth : T.rest.length+1 ≤ depthFactor*(a.log2+2)

theorem Hierarchy.locate_steps (T : Hierarchy α) {a fan depthFactor : ℕ}
    (h : QueryBounds T a fan depthFactor) (q : Point) :
    (T.locate q).steps ≤ ((80*fan+12)*depthFactor+8*fan+8)*(a.log2+2) := by
  have hd := descend_steps q T.root (List.range T.root.size) T.rest
    (by simpa using h.roots) h.children
  calc
    _ ≤ (80*fan+12)*(T.rest.length+1)+8*fan+8 := by
      change (descend q T.root (List.range T.root.size) T.rest).steps+8*T.root.size+8 ≤ _
      have hs := h.roots
      omega
    _ ≤ (80*fan+12)*(depthFactor*(a.log2+2))+8*fan+8 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.depth) _) _
    _ ≤ _ := calc
      _ = ((80*fan+12)*depthFactor)*(a.log2+2)+(8*fan+8) := by ring
      _ ≤ ((80*fan+12)*depthFactor)*(a.log2+2)+(8*fan+8)*(a.log2+2) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = _ := by ring

/-- A certificate for the geometric decrease from bottom to top.
    Every coarser level keeps at most the fraction `ratio/(ratio+1)`. -/
inductive Shrinks (ratio : ℕ) : Array (Node α) → List (Array (Node α)) → Prop
  | bottom {row} : Shrinks ratio row []
  | more {row next rest} : (ratio+1)*row.size ≤ ratio*next.size → Shrinks ratio next rest →
      Shrinks ratio row (next :: rest)

def cells (rows : List (Array (Node α))) : ℕ := (rows.map Array.size).sum

theorem Shrinks.cells_plus {ratio : ℕ} {row : Array (Node α)} {rest : List (Array (Node α))}
    (h : Shrinks ratio row rest) :
    cells (row :: rest)+ratio*row.size ≤ (ratio+1)*(finest row rest).size := by
  induction h with
  | bottom => simp [cells,finest,Nat.add_mul,Nat.add_comm]
  | @more row next rest hSize _ ih =>
    have he : cells (row :: next :: rest) = row.size+cells (next :: rest) := rfl
    rw [he,finest]
    calc
      _ = cells (next :: rest)+(ratio+1)*row.size := by ring
      _ ≤ _ := (Nat.add_le_add_left hSize _).trans ih

theorem Shrinks.cells {ratio : ℕ} {row : Array (Node α)} {rest : List (Array (Node α))}
    (h : Shrinks ratio row rest) :
    cells (row :: rest) ≤ (ratio+1)*(finest row rest).size :=
  (Nat.le_add_right _ _).trans h.cells_plus

def pointerSlots (rows : List (Array (Node α))) : ℕ :=
  (rows.map (fun row => (row.toList.map fun a => a.children.length).sum)).sum

theorem pointerSlots_le {rows : List (Array (Node α))} {fan : ℕ} (h : BoundedChildren fan rows) :
    pointerSlots rows ≤ fan*cells rows := by
  have sumBound (xs : List (Node α)) (hs : ∀ x ∈ xs, x.children.length ≤ fan) :
      (xs.map fun x => x.children.length).sum ≤ fan*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := hs x List.mem_cons_self
      have ht := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have hRow := sumBound row.toList (fun x hx => h row List.mem_cons_self x (Array.mem_toList_iff.mp hx))
    have hRest := ih (fun r hr x hx => h r (List.mem_cons_of_mem row hr) x hx)
    rw [Array.length_toList] at hRow
    simpa only [pointerSlots,cells,List.map_cons,List.sum_cons,Nat.mul_add] using Nat.add_le_add hRow hRest

/-- Retained triangle records, pointer lists and array headers. -/
def Hierarchy.words (T : Hierarchy α) : ℕ :=
  12*cells (T.root :: T.rest)+pointerSlots (T.root :: T.rest)+2*(T.rest.length+1)

theorem Hierarchy.words_linear (T : Hierarchy α) {a fan depthFactor ratio leafFactor : ℕ}
    (hA : 0 < a) (hQuery : QueryBounds T a fan depthFactor) (hShrink : Shrinks ratio T.root T.rest)
    (hLeaf : T.last.size ≤ leafFactor*a) :
    T.words ≤ ((12+fan)*(ratio+1)*leafFactor+6*depthFactor)*a := by
  have hp := pointerSlots_le hQuery.children
  have hCount : cells (T.root :: T.rest) ≤ ((ratio+1)*leafFactor)*a := by
    simpa only [Nat.mul_assoc] using hShrink.cells.trans (Nat.mul_le_mul_left (ratio+1) hLeaf)
  have hl : a.log2+2 ≤ 3*a := by
    have hm := Nat.log2_le_self a
    omega
  have hh := hQuery.depth.trans (Nat.mul_le_mul_left depthFactor hl)
  have hRows : 12*cells (T.root :: T.rest)+pointerSlots (T.root :: T.rest) ≤
      (12+fan)*(((ratio+1)*leafFactor)*a) := calc
    _ ≤ 12*cells (T.root :: T.rest)+fan*cells (T.root :: T.rest) := Nat.add_le_add_left hp _
    _ = (12+fan)*cells (T.root :: T.rest) := (Nat.add_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hCount
  unfold Hierarchy.words
  calc
    _ ≤ (12+fan)*(((ratio+1)*leafFactor)*a)+2*(depthFactor*(3*a)) :=
      Nat.add_le_add hRows (Nat.mul_le_mul_left 2 hh)
    _ = _ := by ring

namespace AreaBackend

open AreaBuckets (Write TaggedQuery LiftHull SubdivisionLocator)

def Labels {ws : List Write} (hull : LiftHull ws) (T : Hierarchy Write) : Prop :=
  ∀ {i : ℕ} {a : Node Write}, T.last[i]? = some a → a.label ∈ hull.vertices ∧
    ∀ q ∈ a.triangle.closed, ∀ z ∈ hull.incident a.label,
      AreaEnvelope.value q z ≤ AreaEnvelope.value q a.label.lift

theorem labels_of_cells {ws : List Write} (hull : LiftHull ws) (T : Hierarchy Write) (R : Set Point)
    (hSites : ∀ {i : ℕ} {a : Node Write}, T.last[i]? = some a → a.label ∈ hull.vertices)
    (hCells : ∀ {i : ℕ} {a : Node Write}, T.last[i]? = some a →
      a.triangle.closed ⊆ AreaEnvelope.Cell R (AreaBuckets.liftedSites ws) a.label.lift) :
    Labels hull T := by
  intro i a he
  refine ⟨hSites he,?_⟩
  intro q hq z hz
  exact (hCells he hq).2 z (hull.incidentSites _ (hSites he) hz)

def lookup (T : Hierarchy Write) (default : Write) (q : TaggedQuery) : Counted Write :=
  let place := T.locate q.query.point
  ⟨(place.out.map fun a => a.2.label).getD default,place.steps+4⟩

def subdivisionLocator {ws : List Write} (hull : LiftHull ws) (qs : List TaggedQuery)
    (T : Hierarchy Write) (default : Write) {R : Set Point}
    (hV : Verified R T.root T.rest) (hQ : ∀ q ∈ qs, q.query.point ∈ interior R)
    (hL : Labels hull T) : SubdivisionLocator hull qs where
  locate := lookup T default
  contains q hq := by
    obtain ⟨i,a,he,hA,_,hClosed⟩ := T.locate_verified hV (hQ q hq)
    have h := hL hA
    simp only [lookup,he,Option.map_some,Option.getD_some]
    exact ⟨h.1,h.2 _ hClosed⟩

theorem subdivisionLocator_steps {ws : List Write} (hull : LiftHull ws) (qs : List TaggedQuery)
    (T : Hierarchy Write) (default : Write) {R : Set Point}
    (hV : Verified R T.root T.rest) (hQ : ∀ q ∈ qs, q.query.point ∈ interior R) (hL : Labels hull T)
    {fan depthFactor : ℕ} (h : QueryBounds T ws.length fan depthFactor) (q : TaggedQuery) :
    ((subdivisionLocator hull qs T default hV hQ hL).locate q).steps ≤
      ((80*fan+12)*depthFactor+8*fan+12)*(ws.length.log2+2) := by
  have he := T.locate_steps h q.query.point
  have hLog : 1 ≤ ws.length.log2+2 := by omega
  have hPlus := Nat.mul_le_mul_left 4 hLog
  change (T.locate q.query.point).steps+4 ≤ _
  rw [show (80*fan+12)*depthFactor+8*fan+12 =
    (80*fan+12)*depthFactor+8*fan+8+4 by omega,Nat.add_mul]
  omega

end AreaBackend

end ConvexLean.AreaPointLocation

end
