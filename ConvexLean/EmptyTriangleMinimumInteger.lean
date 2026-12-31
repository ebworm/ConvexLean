import ConvexLean.EmptyTriangleMinimumHistogram
import ConvexLean.EmptyCoordinates

namespace ConvexLean.EmptyTriangleMinimum

open Cost (Counted)
open EmptyTriangleDualRanks (IntegerData arrangeClockwise_correct anchorInput)
open EmptyTriangleSparseLayer (emptyTriangles all_anchor_triangles_cover_input)

variable {n : Nat} {P : Input n}

private theorem fold_max_initial (f : Fin n → Nat) (xs : List (Fin n)) (initial : Nat) :
    initial ≤ xs.foldl (fun m i => max m (f i)) initial := by
  induction xs generalizing initial with
  | nil => exact le_refl _
  | cons a rest ih => exact (le_max_left initial (f a)).trans (ih _)

private theorem fold_max_member (f : Fin n → Nat) (xs : List (Fin n)) (a : Fin n) (ha : a ∈ xs) (initial : Nat) :
    f a ≤ xs.foldl (fun m i => max m (f i)) initial := by
  induction xs generalizing initial with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (le_max_right initial (f a)).trans (fold_max_initial f rest _)
    · exact ih ha _

def maximumAbsY (d : IntegerData P) : Counted Nat :=
  ⟨(List.finRange n).foldl (fun m i => max m (d.y i).natAbs) 0,16*n+8⟩

def integerFactor (d : IntegerData P) : Int := ((2*(maximumAbsY d).out+1 : Nat) : Int)

theorem integerFactor_pos (d : IntegerData P) : 0 < integerFactor d := by
  unfold integerFactor
  exact_mod_cast Nat.succ_pos (2*(maximumAbsY d).out)

private theorem y_bounds (d : IntegerData P) (a : Fin n) :
    -((maximumAbsY d).out : Int) ≤ d.y a ∧ d.y a ≤ ((maximumAbsY d).out : Int) := by
  have hNat := fold_max_member (fun i => (d.y i).natAbs) (List.finRange n) a (List.mem_finRange a) 0
  have hAbs : |d.y a| ≤ ((maximumAbsY d).out : Int) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hNat
  exact abs_le.mp hAbs

private theorem horizontal_stretch_lt (d : IntegerData P) (a b : Fin n) (h : d.x a < d.x b) :
    integerFactor d*d.x a+d.y a < integerFactor d*d.x b+d.y b := by
  have ha := y_bounds d a
  have hb := y_bounds d b
  have hGap : 1 ≤ d.x b-d.x a := by omega
  have hMul := mul_le_mul_of_nonneg_left hGap (integerFactor_pos d).le
  rw [mul_one,mul_sub] at hMul
  have hFactor : integerFactor d = 2*((maximumAbsY d).out : Int)+1 := by simp [integerFactor]
  omega

theorem integer_stretch_x_injective (d : IntegerData P) :
    Function.Injective fun a => integerFactor d*d.x a+d.y a := by
  intro a b he
  rcases lt_trichotomy (d.x a) (d.x b) with h | h | h
  · exact ((horizontal_stretch_lt d a b h).ne he).elim
  · change integerFactor d*d.x a+d.y a = integerFactor d*d.x b+d.y b at he
    have hY : d.y a = d.y b := by rw [h] at he; omega
    apply P.distinct
    rw [← d.represents a,← d.represents b,h,hY]
  · exact ((horizontal_stretch_lt d b a h).ne he.symm).elim

noncomputable def stretch (k : ℝ) (p : Point) : Point := (k*p.1+p.2,p.2)

noncomputable def stretchLinear (k : ℝ) : Point →ₗ[ℝ] Point where
  toFun := stretch k
  map_add' a b := by apply Prod.ext <;> simp [stretch]; ring
  map_smul' r a := by apply Prod.ext <;> simp [stretch,smul_eq_mul]; ring

noncomputable def stretchHomeomorph (k : ℝ) (hk : k ≠ 0) : Point ≃ₜ Point where
  toFun := stretch k
  invFun := fun q => ((q.1-q.2)/k,q.2)
  left_inv := by intro p; apply Prod.ext <;> simp [stretch]; field_simp [hk]
  right_inv := by intro p; apply Prod.ext <;> simp [stretch]; field_simp [hk]; ring
  continuous_toFun := ((continuous_const.mul continuous_fst).add continuous_snd).prodMk continuous_snd
  continuous_invFun := ((continuous_fst.sub continuous_snd).div_const k).prodMk continuous_snd

noncomputable def stretched (P : Input n) (k : ℝ) (hk : k ≠ 0) : Input n :=
  ⟨fun a => stretch k (P.pt a),(stretchHomeomorph k hk).injective.comp P.distinct⟩

theorem stretched_generalPosition (P : Input n) (k : ℝ) (hk : k ≠ 0) (hGP : Projection.GeneralPosition P) :
    Projection.GeneralPosition (stretched P k hk) := by
  intro a b c hab hac hbc
  have hDet : orient (stretch k (P.pt a)) (stretch k (P.pt b)) (stretch k (P.pt c)) =
      k*orient (P.pt a) (P.pt b) (P.pt c) := by simp only [orient,stretch]; ring
  change orient (stretch k (P.pt a)) (stretch k (P.pt b)) (stretch k (P.pt c)) ≠ 0
  rw [hDet]
  exact mul_ne_zero hk (hGP a b c hab hac hbc)

theorem stretched_emptyConvex_iff (P : Input n) (k : ℝ) (hk : k ≠ 0) (s : Finset (Fin n)) :
    InEmptyConvexPosition (stretched P k hk) s ↔ InEmptyConvexPosition P s := by
  let homeo := stretchHomeomorph k hk
  have hPts : pts (stretched P k hk) s = stretchLinear k '' pts P s := by
    rw [pts,pts,Set.image_image]
    rfl
  have hPos : InConvexPosition (pts (stretched P k hk) s) ↔ InConvexPosition (pts P s) := by
    rw [hPts]
    exact position_linear_image_iff _ homeo.injective _
  have hHull : convexHull ℝ (pts (stretched P k hk) s) = homeo '' convexHull ℝ (pts P s) := by
    rw [hPts,← (stretchLinear k).image_convexHull]
    rfl
  have hInterior : interior (convexHull ℝ (pts (stretched P k hk) s)) =
      homeo '' interior (convexHull ℝ (pts P s)) := by rw [hHull,homeo.image_interior]
  refine and_congr hPos ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · apply h z
    rw [hInterior]
    exact ⟨_,hz,rfl⟩
  · rw [hInterior] at hz
    obtain ⟨q,hq,he⟩ := hz
    have he' : q = P.pt z := homeo.injective he
    exact h z (he' ▸ hq)

theorem stretched_polygons (P : Input n) (k : ℝ) (hk : k ≠ 0) :
    EmptyDagSolve.actualPolygons (stretched P k hk) = EmptyDagSolve.actualPolygons P := by
  ext s
  simp [stretched_emptyConvex_iff]

private theorem factor_real_ne (d : IntegerData P) : (integerFactor d : ℝ) ≠ 0 := by
  exact_mod_cast (integerFactor_pos d).ne'

noncomputable def normalized (d : IntegerData P) : Input n := stretched P (integerFactor d) (factor_real_ne d)

/-- Store the transformed integer coordinates once before choosing the
    counting branch. No search over point pairs is needed. -/
noncomputable def integerStretch (d : IntegerData P) : Counted (IntegerData (normalized d)) :=
  let scan := maximumAbsY d
  let factor : Int := ((2*scan.out+1 : Nat) : Int)
  let xs := Vector.ofFn fun i => factor*d.x i+d.y i
  let ys := Vector.ofFn d.y
  ⟨⟨xs.get,ys.get,fun i => by
    change ((xs[i.val] : ℝ),(ys[i.val] : ℝ)) = stretch (integerFactor d) (P.pt i)
    simp only [xs,ys,Vector.getElem_ofFn]
    rw [← d.represents i]
    simp [stretch,integerFactor,factor,scan]⟩,scan.steps+32*n+12⟩

theorem integerStretch_steps (d : IntegerData P) : (integerStretch d).steps = 48*n+20 := by
  simp [integerStretch,maximumAbsY]; omega

private theorem fold_max_lt (f : Fin n → Nat) (xs : List (Fin n)) (initial bound : Nat)
    (hInit : initial < bound) (hEntries : ∀ i ∈ xs, f i < bound) :
    xs.foldl (fun m i => max m (f i)) initial < bound := by
  induction xs generalizing initial with
  | nil => exact hInit
  | cons i xs ih =>
    exact ih _ (max_lt hInit (hEntries i List.mem_cons_self)) (fun j hj => hEntries j (List.mem_cons_of_mem _ hj))

theorem integerStretch_width (d : IntegerData P) (w : Nat)
    (hx : ∀ i, (d.x i).natAbs < 2^w) (hy : ∀ i, (d.y i).natAbs < 2^w) (i : Fin n) :
    ((integerStretch d).out.x i).natAbs < 2^(2*w+2) ∧ ((integerStretch d).out.y i).natAbs < 2^w := by
  let bound := 2^w
  have hPositive : 0 < bound := Nat.pow_pos (by decide : 0 < 2)
  have hMax : (maximumAbsY d).out < bound := fold_max_lt (fun i => (d.y i).natAbs) (List.finRange n) 0 bound
    hPositive (fun j _ => hy j)
  have hFactor : (integerFactor d).natAbs ≤ 2*bound := by
    simp only [integerFactor,Int.natAbs_natCast]
    omega
  have hX : (integerStretch d).out.x i = integerFactor d*d.x i+d.y i := by
    change (Vector.ofFn (fun j => integerFactor d*d.x j+d.y j))[i.val] = _
    rw [Vector.getElem_ofFn]
  have hY : (integerStretch d).out.y i = d.y i := by
    change (Vector.ofFn d.y)[i.val] = _
    rw [Vector.getElem_ofFn]
  refine ⟨?_,by rw [hY]; exact hy i⟩
  have hAbs : |integerFactor d*d.x i+d.y i| ≤ |integerFactor d| * |d.x i| + |d.y i| := by
    rw [← abs_mul]
    exact abs_add_le _ _
  simp only [Int.abs_eq_natAbs,← Int.natCast_mul,← Int.natCast_add] at hAbs
  have hAbsNat : (integerFactor d*d.x i+d.y i).natAbs ≤
      (integerFactor d).natAbs*(d.x i).natAbs+(d.y i).natAbs := by exact_mod_cast hAbs
  rw [hX]
  have hProd := Nat.mul_le_mul hFactor (hx i).le
  change (integerFactor d).natAbs*(d.x i).natAbs ≤ 2*bound*bound at hProd
  have hBase : 2^(2*w+2) = 4*(bound*bound) := by
    rw [Nat.pow_add,two_mul w,Nat.pow_add]
    dsimp [bound]
    ring
  rw [hBase]
  have hYle : (d.y i).natAbs ≤ bound := (hy i).le
  have hSquare : bound ≤ bound*bound := Nat.le_mul_of_pos_right _ hPositive
  calc
    _ ≤ (integerFactor d).natAbs*(d.x i).natAbs+(d.y i).natAbs := hAbsNat
    _ ≤ 2*(bound*bound)+bound := by simpa only [Nat.mul_assoc] using Nat.add_le_add hProd hYle
    _ ≤ 3*(bound*bound) := by omega
    _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos hPositive hPositive)

theorem normalized_x_injective (d : IntegerData P) : Function.Injective fun i => ((normalized d).pt i).1 := by
  intro a b he
  have h (i : Fin n) : ((normalized d).pt i).1 = ((integerFactor d*d.x i+d.y i : Int) : ℝ) := by
    change (stretch (integerFactor d) (P.pt i)).1 = _
    rw [← d.represents i]
    simp [stretch]
  change ((normalized d).pt a).1 = ((normalized d).pt b).1 at he
  rw [h a,h b] at he
  exact integer_stretch_x_injective d (by exact_mod_cast he)

theorem normalized_generalPosition (d : IntegerData P) (hGP : Projection.GeneralPosition P) :
    Projection.GeneralPosition (normalized d) := stretched_generalPosition P _ _ hGP

theorem normalized_polygons (d : IntegerData P) :
    EmptyDagSolve.actualPolygons (normalized d) = EmptyDagSolve.actualPolygons P := stretched_polygons P _ _

theorem normalized_triangles (d : IntegerData P) : emptyTriangles (normalized d) = emptyTriangles P := by
  unfold emptyTriangles
  rw [normalized_polygons d]

private theorem setup_absorbed (d : IntegerData P) (hGP : Projection.GeneralPosition P) :
    (integerStretch d).steps+4 ≤ 200*min ((emptyTriangles P).card+1) (threshold n) := by
  let transformed := (integerStretch d).out
  have hGP' := normalized_generalPosition d hGP
  have hx := normalized_x_injective d
  obtain ⟨D,_⟩ := arrangeClockwise_correct transformed.comparisons hGP' hx
  have hT := all_anchor_triangles_cover_input (anchorInput transformed.comparisons D) hGP' hx
  rw [normalized_triangles d] at hT
  have hSquare := square_le_threshold n
  have hnB : n+1 ≤ threshold n := (by nlinarith : n+1 ≤ (n+1)^2).trans hSquare
  rw [integerStretch_steps]
  rcases le_total ((emptyTriangles P).card+1) (threshold n) with h | h
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right h]
    omega

noncomputable def countInteger (d : IntegerData P) (hGP : Projection.GeneralPosition P) : Counted Nat :=
  let setup := integerStretch d
  let result := countMinimum setup.out.comparisons (normalized_generalPosition d hGP)
  ⟨result.out,setup.steps+result.steps+4⟩

noncomputable def histogramInteger (d : IntegerData P) (hGP : Projection.GeneralPosition P) (cap : Nat) : Counted (List Nat) :=
  let setup := integerStretch d
  let result := histogramMinimum setup.out.comparisons (normalized_generalPosition d hGP) cap
  ⟨result.out,setup.steps+result.steps+4⟩

theorem countInteger_correct (d : IntegerData P) (hGP : Projection.GeneralPosition P) :
    (countInteger d hGP).out = (EmptyDagSolve.actualPolygons P).card := by
  change (countMinimum (integerStretch d).out.comparisons (normalized_generalPosition d hGP)).out = _
  rw [countMinimum_correct _ _ (normalized_x_injective d),normalized_polygons d]

theorem histogramInteger_correct (d : IntegerData P) (hGP : Projection.GeneralPosition P) (cap k : Nat) (hk : k ≤ cap) :
    (histogramInteger d hGP cap).out[cap-k]?.getD 0 =
      ((EmptyDagSolve.actualPolygons P).filter fun s => s.card = k+3).card := by
  change (histogramMinimum (integerStretch d).out.comparisons (normalized_generalPosition d hGP) cap).out[cap-k]?.getD 0 = _
  rw [histogramMinimum_correct _ _ (normalized_x_injective d) cap k hk,normalized_polygons d]

theorem countInteger_rate (d : IntegerData P) (hGP : Projection.GeneralPosition P) :
    (countInteger d hGP).steps ≤ 32100000200*min ((emptyTriangles P).card+1) (threshold n) := by
  have hPlan := countMinimum_rate (integerStretch d).out.comparisons (normalized_generalPosition d hGP) (normalized_x_injective d)
  rw [normalized_triangles d] at hPlan
  have hSetup := setup_absorbed d hGP
  change (integerStretch d).steps+(countMinimum (integerStretch d).out.comparisons (normalized_generalPosition d hGP)).steps+4 ≤ _
  omega

theorem histogramInteger_rate (d : IntegerData P) (hGP : Projection.GeneralPosition P) (cap : Nat) :
    (histogramInteger d hGP cap).steps ≤ 95000000200*((cap+1)*min ((emptyTriangles P).card+1) (threshold n)) := by
  have hPlan := histogramMinimum_rate (integerStretch d).out.comparisons (normalized_generalPosition d hGP) (normalized_x_injective d) cap
  rw [normalized_triangles d] at hPlan
  have hSetup := (setup_absorbed d hGP).trans (Nat.mul_le_mul_left 200 (Nat.le_mul_of_pos_left _ (Nat.succ_pos cap)))
  change (integerStretch d).steps+4 ≤ 200*((cap+1)*min ((emptyTriangles P).card+1) (threshold n)) at hSetup
  change (integerStretch d).steps+(histogramMinimum (integerStretch d).out.comparisons (normalized_generalPosition d hGP) cap).steps+4 ≤ _
  omega

end ConvexLean.EmptyTriangleMinimum
