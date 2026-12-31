import ConvexLean.PolygonFunnelTangentCandidateVisibility

/-! Identify which side path contributes each edge of the genuine funnel
trace. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PathRepresentation (Walk)
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def FunnelBoundary.rightArm {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q) :
    List (Fin n) := B.cusp :: B.v :: B.right

private theorem last_of_walk {V : Type*} {E : V → V → Prop} {a b : V} {path : List V}
    (h : Walk E a b path) : (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem walk_with_pair_provenance {V : Type*} {a b : V} {path : List V}
    {rel : V → V → Prop} (h : (a :: path).getLast? = some b)
    (hRel : ∀ u v, [u,v] <:+: a :: path → rel u v) :
    Walk rel a b path := by
  induction path generalizing a with
  | nil =>
    have hEq : a = b := Option.some.inj h
    subst b
    exact .nil _
  | cons v rest ih =>
    have hTail : v :: rest <:+: a :: v :: rest :=
      (show v :: rest <:+: [a] ++ (v :: rest) from List.infix_append_right)
    exact .cons (hRel a v List.infix_append_left)
      (ih (by rwa [← List.getLast?_cons_cons]) (fun u w h => hRel u w (h.trans hTail)))

/-- The trace consists exactly of forward left-arm edges, the directed
portal, and backward right-arm edges. -/
theorem FunnelBoundary.trace_edge_on_arm_or_portal {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) {a b : Fin n} (he : (a,b) ∈ B.trace.edges) :
    [a,b] <:+: B.leftArm ∨ (a,b) = (p,q) ∨ [b,a] <:+: B.rightArm := by
  let rel (u v : Fin n) := [u,v] <:+: B.leftArm ∨ (u,v) = (p,q) ∨ [v,u] <:+: B.rightArm
  have hL : Walk rel B.cusp p (B.u :: B.left) :=
    walk_with_pair_provenance (last_of_walk (F.suffix_from_cusp B.left_path)) (fun _ _ h => Or.inl h)
  have hQ : B.rightArm.reverse.head? = some q := by
    rw [List.head?_reverse]
    exact last_of_walk (F.suffix_from_cusp B.right_path)
  obtain ⟨rightTail,hTail⟩ := List.head?_eq_some_iff.mp hQ
  have hCusp : B.rightArm.reverse.getLast? = some B.cusp := by
    simp only [List.getLast?_reverse,FunnelBoundary.rightArm,List.head?_cons]
  have hR : Walk rel q B.cusp rightTail := by
    apply walk_with_pair_provenance (show (q :: rightTail).getLast? = some B.cusp from hTail ▸ hCusp)
    intro u v h
    exact Or.inr (Or.inr (reverse_pair_infix (hTail.symm ▸ h)))
  have hRoute := hL.append (.cons (Or.inr (Or.inl rfl)) hR)
  have hClose : Walk rel B.cusp B.cusp (B.cycleVertices.tail ++ [B.cusp]) := by
    have hList : B.cycleVertices.tail ++ [B.cusp] = (B.u :: B.left) ++ (q :: rightTail) := by
      rw [← hTail]
      simp [FunnelBoundary.cycleVertices,FunnelBoundary.rightArm,List.append_assoc]
    rw [hList]
    exact hRoute
  exact Trace.ofCycle_arcs B.cycleVertices_nodup _ rfl hClose he

end

end ConvexLean.PolygonVisibility.ParentJournal
