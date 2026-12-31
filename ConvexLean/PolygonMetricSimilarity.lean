import ConvexLean.PolygonShear
import ConvexLean.CoordinateFastShear
import ConvexLean.PolygonGeodesic

namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open scoped Topology

noncomputable section

variable {n : Nat} {R : Set Point}

def similarity (k : ℝ) (p : Point) : Point := (p.1+k*p.2,p.2-k*p.1)

def similarityFactor (k : ℝ) : ℝ := Real.sqrt (1+k^2)

theorem similarityFactor_pos (k : ℝ) : 0 < similarityFactor k :=
  Real.sqrt_pos.mpr (by positivity)

def similarityMap (k : ℝ) : Point →ₗ[ℝ] Point where
  toFun := similarity k
  map_add' a b := by apply Prod.ext <;> simp [similarity] <;> ring
  map_smul' r a := by apply Prod.ext <;> simp [similarity,smul_eq_mul] <;> ring

def similarityHomeomorph (k : ℝ) : Point ≃ₜ Point where
  toFun := similarity k
  invFun := fun q => ((q.1-k*q.2)/(1+k^2),(q.2+k*q.1)/(1+k^2))
  left_inv := by
    intro p
    have h : (1+k^2 : ℝ) ≠ 0 := by positivity
    apply Prod.ext <;> simp [similarity] <;> field_simp [h] <;> ring
  right_inv := by
    intro p
    have h : (1+k^2 : ℝ) ≠ 0 := by positivity
    apply Prod.ext <;> simp [similarity] <;> field_simp [h] <;> ring
  continuous_toFun := by unfold similarity; fun_prop
  continuous_invFun := by fun_prop

theorem similarity_injective (k : ℝ) : Function.Injective (similarity k) := (similarityHomeomorph k).injective

/-- Use a stored indexed array for the transformed points. -/
def similarInput (P : Input n) (k : ℝ) : Input n :=
  let coords := Vector.ofFn fun i => similarity k (P.pt i)
  ⟨coords.get,fun i j he => P.distinct (similarity_injective k (by
    change coords[i.val] = coords[j.val] at he
    simpa [coords] using he))⟩

@[simp] theorem similarInput_pt (P : Input n) (k : ℝ) (i : Fin n) :
    (similarInput P k).pt i = similarity k (P.pt i) := by
  change (Vector.ofFn fun i => similarity k (P.pt i))[i.val] = _
  exact Vector.getElem_ofFn _

theorem orient_similarity (k : ℝ) (a b c : Point) :
    orient (similarity k a) (similarity k b) (similarity k c) = (1+k^2)*orient a b c := by
  simp only [orient,similarity]
  ring

theorem similarInput_general (P : Input n) (k : ℝ) (hGP : Projection.GeneralPosition P) :
    Projection.GeneralPosition (similarInput P k) := by
  intro a b c hab hac hbc
  simp only [similarInput_pt,orient_similarity]
  exact mul_ne_zero (by positivity) (hGP a b c hab hac hbc)

theorem metricInput_horizontal (P : Input n) :
    Function.Injective fun i => ((similarInput P (shearCoefficient P)).pt i).1 := by
  intro i j he
  apply sheared_x_injective P
  simpa [similarity,sheared,shear] using he

theorem similarity_segment (k : ℝ) (a b : Point) :
    similarity k '' segment ℝ a b = segment ℝ (similarity k a) (similarity k b) :=
  image_segment ℝ (similarityMap k).toAffineMap a b

theorem similarity_openSegment (k : ℝ) (a b : Point) :
    similarity k '' openSegment ℝ a b = openSegment ℝ (similarity k a) (similarity k b) :=
  image_openSegment ℝ (similarityMap k).toAffineMap a b

theorem sees_similarity_iff (k : ℝ) (a b : Point) :
    Sees (similarity k '' R) (similarity k a) (similarity k b) ↔ Sees R a b := by
  unfold Sees
  rw [← similarity_segment,Set.image_subset_image_iff (similarity_injective k)]

theorem euclideanDistance_similarity (k : ℝ) (a b : Point) :
    euclideanDistance (similarity k a) (similarity k b) = similarityFactor k * euclideanDistance a b := by
  have hSq : ((similarity k b).1-(similarity k a).1)^2+((similarity k b).2-(similarity k a).2)^2 =
      (1+k^2)*((b.1-a.1)^2+(b.2-a.2)^2) := by simp only [similarity]; ring
  rw [euclideanDistance,hSq,Real.sqrt_mul (by positivity)]
  rfl

theorem similarInput_walk_iff (P : Input n) (k : ℝ) {a b : Fin n} {xs : List (Fin n)} :
    VertexWalk (similarInput P k) (similarity k '' R) a b xs ↔ VertexWalk P R a b xs := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons hEdge _ ih => exact .cons ((sees_similarity_iff _ _ _).mp (by simpa only [similarInput_pt] using hEdge)) ih
  · intro h
    induction h with
    | nil => exact .nil _
    | cons hEdge _ ih =>
      exact .cons (by simpa only [similarInput_pt] using (sees_similarity_iff k _ _).mpr hEdge) ih

theorem walkDistance_similarity (P : Input n) (k : ℝ) (a : Fin n) (xs : List (Fin n)) :
    walkDistance (similarInput P k) a xs = similarityFactor k * walkDistance P a xs := by
  induction xs generalizing a with
  | nil => simp [walkDistance]
  | cons b rest ih => simp only [walkDistance,similarInput_pt,euclideanDistance_similarity,ih,mul_add]

structure MetricInput (n : Nat) where
  points : Input n
  factor : ℝ

def prepareMetricInput (P : Input n) : Counted (MetricInput n) :=
  let e := CoordinateFastShear.extrema P
  let k := e.out.1/(2*(1+e.out.2))
  ⟨⟨similarInput P k,similarityFactor k⟩,e.steps+32*n+16⟩

theorem prepareMetricInput_out (P : Input n) :
    (prepareMetricInput P).out = ⟨similarInput P (shearCoefficient P),similarityFactor (shearCoefficient P)⟩ := by
  simp [prepareMetricInput,CoordinateFastShear.extrema_out,shearCoefficient]

theorem prepareMetricInput_steps (P : Input n) :
    (prepareMetricInput P).steps ≤ 180*(n.log2+2)*(n+1) := by
  have h := CoordinateFastShear.extrema_steps P
  have hMax : max 1 n ≤ n+1 := max_le (by omega) (by omega)
  have hSort := Nat.mul_le_mul_left (104*(n.log2+2)) hMax
  have hL : 2*(n+1) ≤ (n.log2+2)*(n+1) := Nat.mul_le_mul_right _ (by omega)
  have hLinear := Nat.mul_le_mul_left 76 hL
  change (CoordinateFastShear.extrema P).steps+32*n+16 ≤ _
  simp only [Nat.mul_assoc] at h hSort hLinear ⊢
  omega

end
end ConvexLean.PolygonVisibility
