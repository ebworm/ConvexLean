import ConvexLean.PolygonFanWords
import ConvexLean.PolygonCliqueGeometry
import ConvexLean.EmptyReduction
import ConvexLean.PrunedCounts

/-! Canonical fan words enumerate the vertex sets of visible cliques. -/
namespace ConvexLean.PolygonVisibility

open Projection (RightVertex terrainPoint indices Angular)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem pairwise_of_members {V : Type*} {r : V → V → Prop} (symm : Symmetric r) {xs : List V}
    (h : xs.Pairwise r) {a b : V} (ha : a ∈ xs) (hb : b ∈ xs) (hNe : a ≠ b) : r a b := by
  induction xs with
  | nil => simp at ha
  | cons x rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hax | ha
    · rcases List.mem_cons.mp hb with hbx | hb
      · exact (hNe (hax.trans hbx.symm)).elim
      · simpa only [hax] using head b hb
    · rcases List.mem_cons.mp hb with hbx | hb
      · simpa only [hbx] using symm (head a ha)
      · exact ih tail ha hb

theorem CanonicalVisibilityWord.nodup {w : List (Fin n)} (hw : CanonicalVisibilityWord P R w) : w.Nodup := by
  rcases hw with rfl | ⟨p, qs, rfl, _, hPair⟩
  · exact List.nodup_nil
  · exact Projection.anchored_nodup_of_angular (hPair.imp And.left)

theorem CanonicalVisibilityWord.eq_of_toFinset (hGP : Projection.GeneralPosition P) {u v : List (Fin n)}
    (hu : CanonicalVisibilityWord P R u) (hv : CanonicalVisibilityWord P R v) (h : u.toFinset = v.toFinset) :
    u = v := by
  rcases hu with rfl | ⟨p, qs, rfl, _, hQ⟩ <;> rcases hv with rfl | ⟨q, rs, rfl, _, hR⟩
  · rfl
  · have hq : q ∈ (q :: indices rs).toFinset := by simp
    rw [← h] at hq
    simpa using hq
  · have hp : p ∈ (p :: indices qs).toFinset := by simp
    rw [h] at hp
    simpa using hp
  · obtain rfl := EmptyDagSolve.anchor_eq_of_vertices_set_eq qs rs h
    obtain rfl := EmptyDagSolve.angular_word_set_eq hGP (hQ.imp And.left) (hR.imp And.left) h
    rfl

theorem FanModel.visible_of_word (F : FanModel P R) {w : List (Fin n)} (h : CanonicalVisibilityWord P R w) :
    VisibleClique R P w.toFinset := by
  rcases h with rfl | ⟨p, qs, rfl, hSee, hPair⟩
  · simp [VisibleClique]
  · intro a ha b hb
    have same (q : Fin n) : Sees R (P.pt q) (P.pt q) := by
      rw [Sees, segment_same]
      exact Set.singleton_subset_iff.mpr (F.boundary.closed.closure_eq ▸ frontier_subset_closure (F.boundary.vertices q))
    rw [List.mem_toFinset, List.mem_cons] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · simpa only [ha, hb] using same p
    · obtain ⟨v, hv, hV⟩ := List.mem_map.mp hb
      simpa only [ha, ← hV] using hSee v hv
    · obtain ⟨v, hv, hV⟩ := List.mem_map.mp ha
      rw [hb, ← hV, Sees, segment_symm]
      exact hSee v hv
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      let symmetric := fun x y : RightVertex P p => Sees R (P.pt x.val) (P.pt y.val)
      have hSymm : Symmetric symmetric := by
        intro x y hxy
        change Sees R (P.pt y.val) (P.pt x.val)
        rw [Sees, segment_symm]
        exact hxy
      have hp : qs.Pairwise symmetric := hPair.imp (fun h => h.2)
      by_cases he : u = v
      · subst v; exact same u.val
      · exact pairwise_of_members hSymm hp hu hv he

theorem FanModel.word_of_visible (F : FanModel P R) (s : Finset (Fin n)) (h : VisibleClique R P s) :
    ∃ w, CanonicalVisibilityWord P R w ∧ w.toFinset = s := by
  by_cases hLarge : 3 ≤ s.card
  · obtain ⟨z, hz, hFar⟩ := F.farLeft
    have hOut : z ∉ convexHull ℝ (pts P s) := by
      let right := {x : Point | z.1 < x.1}
      have hConv : Convex ℝ right := convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _
      have hSub : pts P s ⊆ right := by rintro _ ⟨v, _, rfl⟩; exact hFar v
      intro hIn
      have hLt := convexHull_min hSub hConv hIn
      change z.1 < z.1 at hLt
      exact (lt_irrefl z.1) hLt
    have hHull := (clique_iff_empty_convex_contained F.generalPosition F.boundary.vertices F.exterior ⟨z, hz, hOut⟩).mp h
    obtain ⟨p, qs, hAng, _, hS, _⟩ := Projection.empty_subset_clique P F.horizontal F.generalPosition s hHull.1 hLarge
    have hp : p ∈ s := by rw [← hS, List.mem_toFinset]; exact List.mem_cons_self
    have hQ (v : RightVertex P p) (hv : v ∈ qs) : v.val ∈ s := by
      rw [← hS, List.mem_toFinset]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
    refine ⟨p :: indices qs, Or.inr ⟨p, qs, rfl, fun v hv => h _ hp _ (hQ v hv), ?_⟩, hS⟩
    apply List.Pairwise.imp_of_mem _ hAng
    intro u v hu hv hE
    exact ⟨hE.1, h _ (hQ u hu) _ (hQ v hv)⟩
  · have hCases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases hCases with he | he | he
    · obtain rfl := Finset.card_eq_zero.mp he
      exact ⟨[], Or.inl rfl, rfl⟩
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp he
      exact ⟨[p], Or.inr ⟨p, [], rfl, by simp, .nil⟩, by simp⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
      rcases lt_or_gt_of_ne (fun he => hab (F.horizontal he)) with hAB | hBA
      · refine ⟨[a, b], Or.inr ⟨a, [⟨b, hAB⟩], rfl, ?_, by simp⟩, by simp⟩
        intro v hv
        obtain rfl := List.mem_singleton.mp hv
        exact h _ (by simp) _ (by simp)
      · refine ⟨[b, a], Or.inr ⟨b, [⟨a, hBA⟩], rfl, ?_, by simp⟩, by ext v; simp [or_comm]⟩
        intro v hv
        obtain rfl := List.mem_singleton.mp hv
        exact h _ (by simp) _ (by simp)

end
end ConvexLean.PolygonVisibility
