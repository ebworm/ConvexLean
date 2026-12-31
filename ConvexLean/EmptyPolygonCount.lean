import ConvexLean.PrunedCounts

/-! Exact geometric interpretation of the all-anchor path count. -/

namespace ConvexLean.EmptyDagSolve

open Cost (Counted)
open Projection

variable {n : ℕ} {P : Input n} {p : Fin n}

def AnchorDAG.vertexSets (A : AnchorDAG P p) : List (Finset (Fin n)) :=
  A.words.map (fun qs => (p :: indices qs).toFinset)

theorem AnchorDAG.vertexSets_nodup (A : AnchorDAG P p) (hGP : GeneralPosition P) (hU : A.Unambiguous) :
    A.vertexSets.Nodup := by
  rw [AnchorDAG.vertexSets, List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (A.words_nodup hU)
  intro qs ws hx hy hNe he
  have hX := clique_angular ((A.mem_words qs).mp hx).2
  have hY := clique_angular ((A.mem_words ws).mp hy).2
  exact hNe (angular_word_set_eq hGP hX hY he)

theorem AnchorDAG.vertexSets_disjoint {q : Fin n} (A : AnchorDAG P p) (B : AnchorDAG P q) (hne : p ≠ q) :
    List.Disjoint A.vertexSets B.vertexSets := by
  intro s hA hB
  obtain ⟨xs, _, hx⟩ := List.mem_map.mp hA
  obtain ⟨ys, _, hy⟩ := List.mem_map.mp hB
  exact hne (anchor_eq_of_vertices_set_eq xs ys (hx.trans hy.symm))

noncomputable def actualPolygons (P : Input n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.powerset.filter fun s => 3 ≤ s.card ∧ InEmptyConvexPosition P s

@[simp] theorem mem_actualPolygons (P : Input n) (s : Finset (Fin n)) :
    s ∈ actualPolygons P ↔ 3 ≤ s.card ∧ InEmptyConvexPosition P s := by
  classical
  simp [actualPolygons]

theorem actualPolygons_sheared (P : Input n) : actualPolygons (sheared P) = actualPolygons P := by
  ext s
  simp [emptyPosition_sheared_iff]

def polygonSets (make : (p : Fin n) → AnchorDAG P p) : List (Finset (Fin n)) :=
  (List.finRange n).flatMap fun p => (make p).vertexSets

theorem polygonSets_nodup (make : (p : Fin n) → AnchorDAG P p) (hGP : GeneralPosition P)
    (hU : ∀ p, (make p).Unambiguous) : (polygonSets make).Nodup := by
  apply List.nodup_flatMap.mpr
  exact ⟨fun p _ => (make p).vertexSets_nodup hGP (hU p),
    (List.nodup_finRange n).imp fun hpq => AnchorDAG.vertexSets_disjoint (make _) (make _) hpq⟩

theorem polygonSets_toFinset (make : (p : Fin n) → AnchorDAG P p)
    (hx : Function.Injective fun v => (P.pt v).1) (hGP : GeneralPosition P) :
    (polygonSets make).toFinset = actualPolygons P := by
  classical
  ext s
  simp only [polygonSets, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
    AnchorDAG.vertexSets, List.mem_map, mem_actualPolygons]
  constructor
  · rintro ⟨p, qs, hw, rfl⟩
    obtain ⟨hLong, hClique⟩ := ((make p).mem_words qs).mp hw
    have hAng := clique_angular hClique
    have hNo := anchored_nodup_of_angular hAng
    have hS : 3 ≤ (p :: indices qs).length := by simp only [List.length_cons, List.length_map]; omega
    exact ⟨by rw [List.toFinset_card_of_nodup hNo]; exact hS,
      ((emptyAnchoredPolygon_iff_clique hGP hAng hLong).mpr hClique).2⟩
  · rintro ⟨hLen, hEmpty⟩
    obtain ⟨p, qs, hC, hL, hSet, _⟩ := empty_subset_clique P hx hGP s hEmpty hLen
    exact ⟨p, qs, ((make p).mem_words qs).mpr ⟨hL, hC⟩, hSet⟩

noncomputable def countPolygons (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) :
    Counted ℕ := countAnchors prepare (List.finRange n)

theorem countPolygons_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (hU : ∀ p, (prepare p).out.Unambiguous) :
    (countPolygons P prepare).out = (actualPolygons P).card := by
  let make := fun p => (prepare p).out
  have hGQ : GeneralPosition (sheared P) := (generalPosition_sheared_iff P).mpr hGP
  have hNo := polygonSets_nodup make hGQ hU
  have hEq := congrArg Finset.card (polygonSets_toFinset make (sheared_x_injective P) hGQ)
  rw [actualPolygons_sheared, List.toFinset_card_of_nodup hNo] at hEq
  have hLength : (polygonSets make).length = ((List.finRange n).map fun p => (prepare p).out.words.length).sum := by
    simp [polygonSets, AnchorDAG.vertexSets, make]
  exact (countAnchors_spec prepare (List.finRange n)).1.trans (hLength.symm.trans hEq)

end ConvexLean.EmptyDagSolve
