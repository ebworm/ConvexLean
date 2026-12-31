import ConvexLean.PolygonCliqueGeometry
import ConvexLean.PathRepresentation

/-! Read visible vertices from shortest boundary-vertex paths. -/
namespace ConvexLean.PolygonVisibility

open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def euclideanDistance (a b : Point) : ℝ := Real.sqrt ((b.1 - a.1)^2 + (b.2 - a.2)^2)

private theorem distance_nonneg (a b : Point) : 0 ≤ euclideanDistance a b := Real.sqrt_nonneg _

private theorem distance_sq (a b : Point) : euclideanDistance a b ^ 2 = (b.1 - a.1)^2 + (b.2 - a.2)^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem euclideanTriangle (a b c : Point) :
    euclideanDistance a c ≤ euclideanDistance a b + euclideanDistance b c ∧
      (orient a c b ≠ 0 → euclideanDistance a c < euclideanDistance a b + euclideanDistance b c) := by
  let lab := euclideanDistance a b
  let lbc := euclideanDistance b c
  let lac := euclideanDistance a c
  let dot := (b.1 - a.1) * (c.1 - b.1) + (b.2 - a.2) * (c.2 - b.2)
  have hn : 0 ≤ lab * lbc := mul_nonneg (distance_nonneg a b) (distance_nonneg b c)
  have hSquare : dot ^ 2 + orient a c b ^ 2 = (lab * lbc) ^ 2 := by
    rw [mul_pow]
    change _ = euclideanDistance a b ^ 2 * euclideanDistance b c ^ 2
    rw [distance_sq a b, distance_sq b c]
    unfold dot orient
    ring
  have hLe : dot ≤ lab * lbc := by
    by_contra! h
    have he := (sq_lt_sq₀ hn (hn.trans h.le)).mpr h
    linarith only [hSquare, he, sq_nonneg (orient a c b)]
  have hLt (h : orient a c b ≠ 0) : dot < lab * lbc := by
    by_contra! he
    have heq := le_antisymm hLe he
    rw [heq] at hSquare
    linarith only [hSquare, sq_pos_of_ne_zero h]
  have hSum : lac ^ 2 = lab ^ 2 + lbc ^ 2 + 2 * dot := by
    change euclideanDistance a c ^ 2 = euclideanDistance a b ^ 2 + euclideanDistance b c ^ 2 + 2 * dot
    rw [distance_sq a c, distance_sq a b, distance_sq b c]
    unfold dot
    ring
  have hc := distance_nonneg a c
  have habbc := add_nonneg (distance_nonneg a b) (distance_nonneg b c)
  refine ⟨(sq_le_sq₀ hc habbc).mp ?_, fun h => (sq_lt_sq₀ hc habbc).mp ?_⟩
  · change lac ^ 2 ≤ (lab + lbc) ^ 2
    nlinarith only [hSum, hLe]
  · change lac ^ 2 < (lab + lbc) ^ 2
    nlinarith only [hSum, hLt h]

theorem strict_triangle_of_noncollinear {a b c : Point} (h : orient a c b ≠ 0) :
    euclideanDistance a c < euclideanDistance a b + euclideanDistance b c := (euclideanTriangle a b c).2 h

def VertexWalk (P : Input n) (R : Set Point) (a b : Fin n) (xs : List (Fin n)) : Prop :=
  Walk (fun i j => Sees R (P.pt i) (P.pt j)) a b xs

def walkDistance (P : Input n) (a : Fin n) : List (Fin n) → ℝ
  | [] => 0
  | v :: tail => euclideanDistance (P.pt a) (P.pt v) + walkDistance P v tail

theorem VertexWalk.distance_le {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs) :
    euclideanDistance (P.pt a) (P.pt b) ≤ walkDistance P a xs := by
  induction h with
  | nil => simp [walkDistance, euclideanDistance]
  | @cons u v w tail _ _ ih =>
    exact (euclideanTriangle (P.pt u) (P.pt v) (P.pt w)).1.trans
      (add_le_add_right ih (euclideanDistance (P.pt u) (P.pt v)))

theorem visible_iff_shortest_hop {a b : Fin n} {xs : List (Fin n)} (hNe : a ≠ b)
    (hGP : Projection.GeneralPosition P) (hw : VertexWalk P R a b xs) (hn : (a :: xs).Nodup)
    (hMin : ∀ ys, VertexWalk P R a b ys → walkDistance P a xs ≤ walkDistance P a ys) :
    Sees R (P.pt a) (P.pt b) ↔ xs = [b] := by
  constructor
  · intro hSee
    have hDirect : VertexWalk P R a b [b] := .cons hSee (.nil b)
    have hLe := hMin [b] hDirect
    change walkDistance P a xs ≤ euclideanDistance (P.pt a) (P.pt b) + 0 at hLe
    rw [add_zero] at hLe
    cases xs with
    | nil => cases hw; exact (hNe rfl).elim
    | cons u rest =>
      cases rest with
      | nil => cases hw with | cons _ tail => cases tail; rfl
      | cons v rest =>
        have hAU : a ≠ u := fun he => (List.nodup_cons.mp hn).1 (he ▸ List.mem_cons_self)
        have hAV : a ≠ v := fun he => (List.nodup_cons.mp hn).1 (he ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hUV : u ≠ v := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (he ▸ List.mem_cons_self)
        have hStrict := strict_triangle_of_noncollinear (hGP a v u hAV hAU hUV.symm)
        cases hw with
        | cons _ hw =>
          cases hw with
          | cons _ hw =>
            have hRest := VertexWalk.distance_le hw
            have hTriangle := (euclideanTriangle (P.pt a) (P.pt v) (P.pt b)).1
            change euclideanDistance (P.pt a) (P.pt u) +
              (euclideanDistance (P.pt u) (P.pt v) + walkDistance P v rest) ≤ _ at hLe
            linarith only [hLe, hRest, hTriangle, hStrict]
  · rintro rfl
    cases hw with
    | cons hv ht => cases ht; exact hv

end
end ConvexLean.PolygonVisibility
