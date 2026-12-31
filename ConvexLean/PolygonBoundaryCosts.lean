import ConvexLean.PolygonShear
import ConvexLean.PolygonReportedEvaluationCost
import ConvexLean.PolygonVisibilityReports
import ConvexLean.EmptyDenseMeasured

/-! All sides of a cyclic polygon appear in any complete visibility report. -/
namespace ConvexLean.PolygonVisibility

open FanPrepare

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

private def PolygonSides.CyclicBoundary.edge (B : S.CyclicBoundary) (p : Fin n) : Fin n × Fin n :=
  if (P.pt p).1 < (P.pt (B.next p)).1 then (p, B.next p) else (B.next p, p)

private theorem PolygonSides.CyclicBoundary.edge_injective (B : S.CyclicBoundary) : Function.Injective B.edge := by
  have hTwo (p : Fin n) : B.next (B.next p) ≠ p := fun h =>
    B.distinctNeighbors (B.next p) ((B.next.symm_apply_apply p).trans h.symm)
  intro p q h
  unfold PolygonSides.CyclicBoundary.edge at h
  split at h <;> split at h
  · exact (Prod.mk.inj h).1
  · obtain ⟨hp, hq⟩ := Prod.mk.inj h
    exact (hTwo q ((congrArg B.next hp).symm.trans hq)).elim
  · obtain ⟨hp, hq⟩ := Prod.mk.inj h
    exact (hTwo p ((congrArg B.next hp).trans hq.symm)).elim
  · exact (Prod.mk.inj h).2

theorem PolygonSides.CyclicBoundary.report_edges (B : S.CyclicBoundary) (F : FanModel P R)
    (rep : Reports P R) (hComplete : rep.Complete) : n ≤ rep.edges.length := by
  have hMem (p : Fin n) : B.edge p ∈ rep.edges := by
    have hSee : Sees R (P.pt p) (P.pt (B.next p)) :=
      (S.onFrontier _ (B.outgoing p)).trans (fun _ h => S.closed.closure_eq ▸ frontier_subset_closure h)
    have hNe := S.distinctEndpoints _ (B.outgoing p)
    unfold PolygonSides.CyclicBoundary.edge
    split
    · rename_i h
      exact hComplete h hSee
    · rename_i h
      have hlt := lt_of_le_of_ne (le_of_not_gt h) (fun he => hNe ((F.horizontal he).symm))
      apply hComplete hlt
      rw [Sees, segment_symm]
      exact hSee
  have hSub : Finset.univ.image B.edge ⊆ rep.edges.toFinset := by
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    exact List.mem_toFinset.mpr (hMem p)
  have hc := Finset.card_le_card hSub
  rw [Finset.card_image_of_injective _ B.edge_injective, Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup rep.nodup] at hc
  exact hc

theorem FanPrepare.Reports.edges_le_square (rep : Reports P R) : rep.edges.length ≤ n ^ 2 := by
  have h := rep.edges.toFinset.card_le_univ
  simpa only [List.toFinset_card_of_nodup rep.nodup, Fintype.card_prod, Fintype.card_fin, pow_two] using h

def PolygonSides.CyclicBoundary.count (B : S.CyclicBoundary) (F : FanModel P R) : Cost.Counted ℕ :=
  let reported := VisibilityReports.run S F
  let result := countReported F reported.out (VisibilityReports.run_complete S F)
  ⟨result.out, reported.steps + result.steps + 2⟩

theorem PolygonSides.CyclicBoundary.count_correct (B : S.CyclicBoundary) (F : FanModel P R) :
    ∃ cliques : Finset (Finset (Fin n)), (∀ s, s ∈ cliques ↔ VisibleClique R P s) ∧
      (B.count F).out = cliques.card :=
  countReported_cliques F (VisibilityReports.run S F).out (VisibilityReports.run_complete S F)

theorem PolygonSides.CyclicBoundary.count_steps (B : S.CyclicBoundary) (F : FanModel P R) (hn : 0 < n) :
    (B.count F).steps ≤ 384 * (n + 1) ^ 3 + 48600000000 * (n ^ 2 * (n.log2 + 2)) + 2 := by
  let r := VisibilityReports.run S F
  have hc : r.out.Complete := VisibilityReports.run_complete S F
  have hCycle : n ≤ r.out.edges.length := B.report_edges F r.out hc
  exact Nat.add_le_add_right (Nat.add_le_add (VisibilityReports.run_verified S F).2
    ((countReported_steps F r.out hc hCycle (hn.trans_le hCycle)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ r.out.edges_le_square)))) _

private def PolygonSides.CyclicBoundary.countAtShear (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hLeft : S.LeftNeighborhood) (Q : Input n) (hQ : Q = ConvexLean.sheared P) : Cost.Counted ℕ := by
  let image := shear (shearCoefficient P) '' R
  let model (A : Input n) := Σ sides : PolygonSides A image, sides.CyclicBoundary × FanModel A image
  let init : model (ConvexLean.sheared P) := ⟨S.sheared, B.sheared, B.shearedFanModel hGP hCompact hOutside hLeft⟩
  let prepared : model Q := hQ.symm ▸ init
  exact prepared.2.1.count prepared.2.2

def PolygonSides.CyclicBoundary.countOriginal (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hLeft : S.LeftNeighborhood) : Cost.Counted ℕ :=
  let memo := EmptyDenseSolve.memoSheared P
  let result := B.countAtShear hGP hCompact hOutside hLeft memo.out.val memo.out.property
  ⟨result.out, memo.steps + result.steps + 4⟩

theorem PolygonSides.CyclicBoundary.countOriginal_correct (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hLeft : S.LeftNeighborhood) : ∃ cliques : Finset (Finset (Fin n)),
      (∀ s, s ∈ cliques ↔ VisibleClique R P s) ∧ (B.countOriginal hGP hCompact hOutside hLeft).out = cliques.card := by
  have hProof (Q : Input n) (hq : Q = ConvexLean.sheared P) : ∃ cliques : Finset (Finset (Fin n)),
      (∀ s, s ∈ cliques ↔ VisibleClique R P s) ∧
      (B.countAtShear hGP hCompact hOutside hLeft Q hq).out = cliques.card := by
    subst Q
    obtain ⟨cliques, hMem, hCount⟩ := B.sheared.count_correct (B.shearedFanModel hGP hCompact hOutside hLeft)
    exact ⟨cliques, fun s => (hMem s).trans (visibleClique_sheared_iff s), hCount⟩
  exact hProof _ (EmptyDenseSolve.memoSheared P).out.property

end
end ConvexLean.PolygonVisibility
