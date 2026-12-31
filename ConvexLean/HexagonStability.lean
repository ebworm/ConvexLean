import ConvexLean.HexagonCoordinates
import ConvexLean.FiniteStability

namespace ConvexLean.HexagonCoordinates

open Filter Topology

def thirdCorner (s : Fin 3) : Fin 6 := ⟨(s.val + 2) % 3, by omega⟩

private theorem eventually_all {I : Type*} [Fintype I] (p : I → ℝ → Prop)
    (h : ∀ i, ∀ᶠ δ in 𝓝 (0 : ℝ), p i δ) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i, p i δ :=
  (finite_eventually Finset.univ p (fun i _ => h i)).mono fun _ hd i => hd i (Finset.mem_univ i)

private theorem eventually_orient (a b c : Fin 6) (i j k : ℕ)
    (h : 0 < orient (vertex 0 a i) (vertex 0 b j) (vertex 0 c k)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < orient (vertex δ a i) (vertex δ b j) (vertex δ c k) := by
  apply eventually_positive_of_continuousAt_zero _ h
  have ha := vertex_continuousAt_zero a i
  have hb := vertex_continuousAt_zero b j
  have hc := vertex_continuousAt_zero c k
  exact ((hb.fst.sub ha.fst).mul (hc.snd.sub ha.snd)).sub ((hb.snd.sub ha.snd).mul (hc.fst.sub ha.fst))

private theorem zero_leftmost (g : Fin 6) (hg : g ≠ 2) (i j : ℕ) : (vertex 0 2 i).1 < (vertex 0 g j).1 := by
  fin_cases g <;> norm_num at hg
  all_goals norm_num [vertex, numerator, denominator, scaled]

private theorem zero_other_sides (s : Fin 3) (i j k l : ℕ) :
    0 < orient (vertex 0 (nextCorner s) j) (vertex 0 (thirdCorner s) k) (vertex 0 (midpointGroup s) l) ∧
      0 < orient (vertex 0 (thirdCorner s) k) (vertex 0 (corner s) i) (vertex 0 (midpointGroup s) l) := by
  fin_cases s <;>
    norm_num [vertex, numerator, denominator, scaled, nextCorner, thirdCorner, corner, midpointGroup, orient]

private theorem zero_corners (s : Fin 3) (i j k : ℕ) :
    0 < orient (vertex 0 (corner s) i) (vertex 0 (nextCorner s) j) (vertex 0 (thirdCorner s) k) := by
  fin_cases s <;> norm_num [vertex, numerator, denominator, scaled, nextCorner, thirdCorner, corner, orient]

def squareDistance (a b : Point) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

private theorem zero_groups_separated (g g' : Fin 6) (hne : g ≠ g') (i j : ℕ) :
    0 < squareDistance (vertex 0 g i) (vertex 0 g' j) := by
  fin_cases g <;> fin_cases g' <;> norm_num at hne
  all_goals norm_num [vertex, numerator, denominator, scaled, squareDistance]

structure Stable (K : ℕ) (δ : ℝ) : Prop where
  positive_den : ∀ g (i : Fin K), 0 < denominator δ g i
  nonflat : ∀ a b c : Fin 6, a < b → b < c → ¬ flatSide a b c → ∀ i j k : Fin K,
    0 < orient (vertex δ (canonicalGroup a) i) (vertex δ (canonicalGroup b) j) (vertex δ (canonicalGroup c) k)
  other_sides : ∀ s (i j k l : Fin K),
    0 < orient (vertex δ (nextCorner s) j) (vertex δ (thirdCorner s) k) (vertex δ (midpointGroup s) l) ∧
      0 < orient (vertex δ (thirdCorner s) k) (vertex δ (corner s) i) (vertex δ (midpointGroup s) l)
  corner_turn : ∀ s (i j k : Fin K),
    0 < orient (vertex δ (corner s) i) (vertex δ (nextCorner s) j) (vertex δ (thirdCorner s) k)
  leftmost : ∀ g : Fin 6, g ≠ 2 → ∀ i j : Fin K, (vertex δ 2 i).1 < (vertex δ g j).1
  separated : ∀ g g' : Fin 6, g ≠ g' → ∀ i j : Fin K, 0 < squareDistance (vertex δ g i) (vertex δ g' j)

private theorem eventually_stable (K : ℕ) : ∀ᶠ δ in 𝓝 (0 : ℝ), Stable K δ := by
  classical
  have hD : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (g : Fin 6) (i : Fin K), 0 < denominator δ g i := by
    apply eventually_all; intro g
    apply eventually_all; intro i
    apply eventually_positive_of_continuousAt_zero
    · unfold denominator; split <;> fun_prop
    · unfold denominator; split <;> norm_num
  have hN : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ a b c : Fin 6, a < b → b < c → ¬ flatSide a b c → ∀ i j k : Fin K,
      0 < orient (vertex δ (canonicalGroup a) i) (vertex δ (canonicalGroup b) j) (vertex δ (canonicalGroup c) k) := by
    apply eventually_all; intro a
    apply eventually_all; intro b
    apply eventually_all; intro c
    by_cases h : a < b ∧ b < c ∧ ¬ flatSide a b c
    · have h' : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i j k : Fin K,
        0 < orient (vertex δ (canonicalGroup a) i) (vertex δ (canonicalGroup b) j) (vertex δ (canonicalGroup c) k) := by
        apply eventually_all; intro i
        apply eventually_all; intro j
        apply eventually_all; intro k
        exact eventually_orient _ _ _ i j k (zero_nonflat h.1 h.2.1 h.2.2 i j k)
      exact h'.mono fun _ hd _ _ _ => hd
    · exact Filter.Eventually.of_forall (fun _ hab hbc hf => (h ⟨hab, hbc, hf⟩).elim)
  have hO : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s (i j k l : Fin K),
      0 < orient (vertex δ (nextCorner s) j) (vertex δ (thirdCorner s) k) (vertex δ (midpointGroup s) l) ∧
        0 < orient (vertex δ (thirdCorner s) k) (vertex δ (corner s) i) (vertex δ (midpointGroup s) l) := by
    apply eventually_all; intro s
    apply eventually_all; intro i
    apply eventually_all; intro j
    apply eventually_all; intro k
    apply eventually_all; intro l
    obtain ⟨h₁, h₂⟩ := zero_other_sides s i j k l
    exact (eventually_orient _ _ _ _ _ _ h₁).and (eventually_orient _ _ _ _ _ _ h₂)
  have hC : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s (i j k : Fin K),
      0 < orient (vertex δ (corner s) i) (vertex δ (nextCorner s) j) (vertex δ (thirdCorner s) k) := by
    apply eventually_all; intro s
    apply eventually_all; intro i
    apply eventually_all; intro j
    apply eventually_all; intro k
    exact eventually_orient _ _ _ _ _ _ (zero_corners s i j k)
  have hL : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ g : Fin 6, g ≠ 2 → ∀ i j : Fin K, (vertex δ 2 i).1 < (vertex δ g j).1 := by
    apply eventually_all; intro g
    by_cases hg : g = 2
    · exact Filter.Eventually.of_forall (fun _ hh => (hh hg).elim)
    · have h' : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i j : Fin K, (vertex δ 2 i).1 < (vertex δ g j).1 := by
        apply eventually_all; intro i
        apply eventually_all; intro j
        have hCont := (vertex_continuousAt_zero g j).fst.sub (vertex_continuousAt_zero 2 i).fst
        exact (eventually_positive_of_continuousAt_zero hCont (sub_pos.mpr (zero_leftmost g hg i j))).mono
          fun _ h => sub_pos.mp h
      exact h'.mono fun _ hd _ => hd
  have hS : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ g g' : Fin 6, g ≠ g' → ∀ i j : Fin K,
      0 < squareDistance (vertex δ g i) (vertex δ g' j) := by
    apply eventually_all; intro g
    apply eventually_all; intro g'
    by_cases hg : g = g'
    · exact Filter.Eventually.of_forall (fun _ hh => (hh hg).elim)
    · have h' : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i j : Fin K, 0 < squareDistance (vertex δ g i) (vertex δ g' j) := by
        apply eventually_all; intro i
        apply eventually_all; intro j
        have ha := vertex_continuousAt_zero g i
        have hb := vertex_continuousAt_zero g' j
        have hCont := ((ha.fst.sub hb.fst).pow 2).add ((ha.snd.sub hb.snd).pow 2)
        exact eventually_positive_of_continuousAt_zero hCont (zero_groups_separated g g' hg i j)
      exact h'.mono fun _ hd _ => hd
  filter_upwards [hD, hN, hO, hC, hL, hS] with δ hd hn ho hc hl hs
  exact ⟨hd, hn, ho, hc, hl, hs⟩

theorem exists_stable (K : ℕ) : ∃ δ > 0, Stable K δ :=
  exists_positive_of_eventually_zero (eventually_stable K)

end ConvexLean.HexagonCoordinates
