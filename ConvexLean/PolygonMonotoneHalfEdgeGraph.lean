import ConvexLean.PolygonHalfEdgeEmbedding
import ConvexLean.PolygonMonotoneSweep
import ConvexLean.PolygonVisibilityTest

/-! The physical graph used to read the faces of a monotone subdivision. -/

namespace ConvexLean.PolygonVisibility.HalfEdge

open Cost (Counted)

noncomputable section

variable {n m : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

private def rightward (P : Input n) (e : Fin n × Fin n) : Fin n × Fin n :=
  if (P.pt e.1).1 < (P.pt e.2).1 then e else e.swap

private theorem rightward_lt (hX : Function.Injective fun u => (P.pt u).1)
    {e : Fin n × Fin n} (hNe : e.1 ≠ e.2) :
    (P.pt (rightward P e).1).1 < (P.pt (rightward P e).2).1 := by
  unfold rightward
  split
  · assumption
  · rename_i h
    exact lt_of_le_of_ne (le_of_not_gt h) (fun he => hNe (hX he.symm))

private theorem rightward_open (P : Input n) (e : Fin n × Fin n) :
    openSegment ℝ (P.pt (rightward P e).1) (P.pt (rightward P e).2) =
      openSegment ℝ (P.pt e.1) (P.pt e.2) := by
  unfold rightward
  split
  · rfl
  · exact openSegment_symm _ _ _

private theorem rightward_boundary_injective (B : S.CyclicBoundary) :
    Function.Injective (fun u => rightward P (u,B.next u)) := by
  have hNoDouble (u v : Fin n) (huv : u = B.next v) (hvu : B.next u = v) : False := by
    have hPrev : B.next.symm u = v := by rw [huv,B.next.symm_apply_apply]
    exact B.distinctNeighbors u (hPrev.trans hvu.symm)
  intro u v h
  change rightward P (u,B.next u) = rightward P (v,B.next v) at h
  by_cases hu : (P.pt u).1 < (P.pt (B.next u)).1 <;>
    by_cases hv : (P.pt v).1 < (P.pt (B.next v)).1 <;>
    simp only [rightward,hu,hv,ite_true,ite_false] at h
  · exact congrArg Prod.fst h
  · exact (hNoDouble u v (congrArg Prod.fst h) (congrArg Prod.snd h)).elim
  · exact (hNoDouble v u (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm).elim
  · exact congrArg Prod.snd h

private theorem side_is_outgoing (B : S.CyclicBoundary) {e : Fin n × Fin n} (he : e ∈ S.sides) :
    e = (e.1,B.next e.1) := by
  rcases B.incident e.1 e he (Or.inl rfl) with h | h
  · exact (S.distinctEndpoints e he (congrArg Prod.snd h).symm).elim
  · exact h

/-- Keep boundary rows in input vertex order, then append the sweep chords.
    The sweep stores each chord from the newer endpoint to the older endpoint. -/
def assembleMonotoneEdges (B : S.CyclicBoundary) (cuts : List (Fin n × Fin n)) :
    Counted (Edges n (n+cuts.length)) :=
  let boundary := (List.finRange n).map (fun u => rightward P (u,B.next u))
  let rows := boundary ++ cuts.map Prod.swap
  ⟨⟨rows.toArray,by simp [rows,boundary]⟩,32*(n+cuts.length)+8⟩

private theorem assembleMonotoneEdges_rows (B : S.CyclicBoundary) (cuts : List (Fin n × Fin n)) :
    (assembleMonotoneEdges B cuts).out.toList =
      (List.finRange n).map (fun u => rightward P (u,B.next u)) ++ cuts.map Prod.swap := by
  simp [assembleMonotoneEdges, Vector.toList]

theorem assembleMonotoneEdges_count (B : S.CyclicBoundary) (cuts : List (Fin n × Fin n)) :
    (assembleMonotoneEdges B cuts).out.toList.length = n+cuts.length ∧
      (assembleMonotoneEdges B cuts).steps = 32*(n+cuts.length)+8 :=
  ⟨Vector.length_toList,rfl⟩

private theorem assembleMonotoneEdges_mem (B : S.CyclicBoundary) (cuts : List (Fin n × Fin n))
    (e : Fin n × Fin n) : e ∈ (assembleMonotoneEdges B cuts).out.toList ↔
      (∃ side ∈ S.sides, rightward P side = e) ∨ (∃ cut ∈ cuts, cut.swap = e) := by
  rw [assembleMonotoneEdges_rows,List.mem_append]
  refine or_congr ?_ List.mem_map
  constructor
  · intro he
    obtain ⟨u,_,hu⟩ := List.mem_map.mp he
    exact ⟨(u,B.next u),B.outgoing u,hu⟩
  · rintro ⟨side,hs,he⟩
    refine List.mem_map.mpr ⟨side.1,by simp,?_⟩
    exact (congrArg (rightward P) (side_is_outgoing B hs)).symm.trans he

theorem assembleMonotoneEdges_edgeBetween (B : S.CyclicBoundary) (cuts : List (Fin n × Fin n))
    (e : Fin n × Fin n) :
    EdgeBetween (assembleMonotoneEdges B cuts).out e.1 e.2 ↔
      e ∈ S.sides ∨ e.swap ∈ S.sides ∨ ∃ c ∈ cuts, e = c ∨ e = c.swap := by
  rw [EdgeBetween]
  change (e ∈ _ ∨ e.swap ∈ _) ↔ _
  rw [assembleMonotoneEdges_mem,assembleMonotoneEdges_mem]
  constructor
  · rintro ((⟨s,hs,h⟩ | ⟨c,hc,h⟩) | (⟨s,hs,h⟩ | ⟨c,hc,h⟩))
    · unfold rightward at h
      split at h
      · exact Or.inl (h ▸ hs)
      · exact Or.inr (Or.inl (by rw [← h,Prod.swap_swap]; exact hs))
    · exact Or.inr (Or.inr ⟨c,hc,Or.inr h.symm⟩)
    · unfold rightward at h
      split at h
      · exact Or.inr (Or.inl (h ▸ hs))
      · exact Or.inl (Prod.swap_injective h ▸ hs)
    · exact Or.inr (Or.inr ⟨c,hc,Or.inl (Prod.swap_injective h).symm⟩)
  · rintro (hs | hs | ⟨c,hc,h | h⟩)
    · by_cases h : (P.pt e.1).1 < (P.pt e.2).1
      · exact Or.inl (Or.inl ⟨e,hs,ite_eq_left h⟩)
      · exact Or.inr (Or.inl ⟨e,hs,ite_eq_right h⟩)
    · by_cases h : (P.pt e.swap.1).1 < (P.pt e.swap.2).1
      · exact Or.inr (Or.inl ⟨e.swap,hs,ite_eq_left h⟩)
      · exact Or.inl (Or.inl ⟨e.swap,hs,(ite_eq_right h).trans (Prod.swap_swap _)⟩)
    · exact Or.inr (Or.inr ⟨c,hc,congrArg Prod.swap h.symm⟩)
    · exact Or.inl (Or.inr ⟨c,hc,h.symm⟩)

private theorem point_on_height {a b : Point} {x : ℝ} (ha : a.1 < x) (hb : x < b.1) :
    (x,height a b x) ∈ openSegment ℝ a b := by
  have hWidth : 0 < b.1-a.1 := sub_pos.mpr (ha.trans hb)
  let t := (x-a.1)/(b.1-a.1)
  have ht : 0 < t := div_pos (sub_pos.mpr ha) hWidth
  have ht' : t < 1 := (div_lt_one hWidth).mpr (by linarith)
  have hMul : t*(b.1-a.1) = x-a.1 := div_mul_cancel₀ _ hWidth.ne'
  have hx : (1-t)*a.1+t*b.1 = x := by linear_combination hMul
  refine ⟨1-t,t,sub_pos.mpr ht',ht,by ring,Prod.ext hx ?_⟩
  change (1-t)*a.2+t*b.2 = height a b x
  rw [← hx,height_affine _ _ _ _ _ _ (by ring : 1-t+t = 1),height_left,
    height_right (sub_ne_zero.mp hWidth.ne')]

private theorem frontier_interior_disjoint {z : Point} (hf : z ∈ frontier R) (hi : z ∈ interior R) : False :=
  ((mem_frontier_iff_notMem_interior (interior_subset hi)).mp hf) hi

/-- The geometric cut certificate needed by the physical graph. -/
structure MonotoneCuts (P : Input n) (R : Set Point) (cuts : List (Fin n × Fin n)) : Prop where
  nodup : cuts.Nodup
  backward : ∀ c ∈ cuts, (P.pt c.2).1 < (P.pt c.1).1
  interior : ∀ c ∈ cuts, openSegment ℝ (P.pt c.1) (P.pt c.2) ⊆ interior R
  separate : ∀ c ∈ cuts, ∀ d ∈ cuts, c ≠ d →
    Disjoint (openSegment ℝ (P.pt c.1) (P.pt c.2)) (openSegment ℝ (P.pt d.1) (P.pt d.2))

private theorem boundary_cut_no_intersection {cuts : List (Fin n × Fin n)} (hCuts : MonotoneCuts P R cuts)
    {s c : Fin n × Fin n} (hs : s ∈ S.sides) (hc : c ∈ cuts) {z : Point}
    (hz : z ∈ openSegment ℝ (P.pt s.1) (P.pt s.2))
    (hz' : z ∈ openSegment ℝ (P.pt c.1) (P.pt c.2)) : False :=
  frontier_interior_disjoint (S.onFrontier s hs (openSegment_subset_segment _ _ _ hz))
    (hCuts.interior c hc hz')

theorem assembleMonotoneEdges_verified (B : S.CyclicBoundary) (cuts : List (Fin n × Fin n))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hCuts : MonotoneCuts P R cuts) :
    let edges := (assembleMonotoneEdges B cuts).out
    edges.toList.Nodup ∧ (∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) ∧
      Pilot.NoCrossing P edges.toList.toFinset := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [assembleMonotoneEdges_rows]
    refine List.nodup_append.mpr ⟨(List.nodup_finRange n).map (rightward_boundary_injective B),
      hCuts.nodup.map Prod.swap_injective,?_⟩
    intro e he f hf heq
    subst f
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hf
    let z := (1/2 : ℝ) • (P.pt v)+(1/2 : ℝ) • (P.pt (B.next v))
    have hz : z ∈ openSegment ℝ (P.pt v) (P.pt (B.next v)) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hz' : z ∈ openSegment ℝ (P.pt c.1) (P.pt c.2) := by
      rw [openSegment_symm ℝ (P.pt c.1) (P.pt c.2)]
      change z ∈ openSegment ℝ (P.pt c.swap.1) (P.pt c.swap.2)
      rw [he,rightward_open]
      exact hz
    exact boundary_cut_no_intersection hCuts (B.outgoing v) hc hz hz'
  · intro e he
    rcases (assembleMonotoneEdges_mem B cuts e).mp he with ⟨s,hs,rfl⟩ | ⟨c,hc,rfl⟩
    · exact rightward_lt hX (S.distinctEndpoints s hs)
    · exact hCuts.backward c hc
  · intro e he f hf hNe x hEL hER hFL hFR hEq
    let z := (x,height (P.pt e.1) (P.pt e.2) x)
    have hzE : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2) := point_on_height hEL hER
    have hzF : z ∈ openSegment ℝ (P.pt f.1) (P.pt f.2) :=
      (show z = (x,height (P.pt f.1) (P.pt f.2) x) from Prod.ext rfl hEq).symm ▸ point_on_height hFL hFR
    rcases (assembleMonotoneEdges_mem B cuts e).mp (List.mem_toFinset.mp he) with ⟨s,hs,rfl⟩ | ⟨c,hc,rfl⟩ <;>
      rcases (assembleMonotoneEdges_mem B cuts f).mp (List.mem_toFinset.mp hf) with ⟨t,ht,rfl⟩ | ⟨d,hd,rfl⟩
    · rw [rightward_open] at hzE hzF
      have hSide := S.uniqueSide s hs t ht z
        (VisibilityTest.openSegment_nonvertex hGP (S.distinctEndpoints s hs) hzE)
        (openSegment_subset_segment _ _ _ hzE) (openSegment_subset_segment _ _ _ hzF)
      exact hNe (congrArg (rightward P) hSide)
    · rw [rightward_open] at hzE
      exact boundary_cut_no_intersection hCuts hs hd hzE (openSegment_symm ℝ (P.pt d.2) (P.pt d.1) ▸ hzF)
    · rw [rightward_open] at hzF
      exact boundary_cut_no_intersection hCuts ht hc hzF (openSegment_symm ℝ (P.pt c.2) (P.pt c.1) ▸ hzE)
    · exact Set.disjoint_left.mp (hCuts.separate c hc d hd (fun h => hNe (congrArg Prod.swap h)))
        (openSegment_symm ℝ (P.pt c.2) (P.pt c.1) ▸ hzE)
        (openSegment_symm ℝ (P.pt d.2) (P.pt d.1) ▸ hzF)

private theorem physical_dart (edges : Edges n m) {e : Fin n × Fin n} (he : e ∈ edges.toList) :
    ∃ d : Dart m, endpoints edges d = e := by
  obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp he
  have hi' : i < m := by simpa using hi
  refine ⟨⟨i,by omega⟩,?_⟩
  simpa [endpoints,hi'] using h

theorem assembleMonotoneEdges_unique_dart (B : S.CyclicBoundary) (cuts : List (Fin n × Fin n))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hCuts : MonotoneCuts P R cuts) (e : Fin n × Fin n)
    (he : e ∈ S.sides ∨ e.swap ∈ S.sides ∨ ∃ c ∈ cuts, e = c ∨ e = c.swap) :
    ∃! d : Dart (n+cuts.length), endpoints (assembleMonotoneEdges B cuts).out d = e := by
  let edges := (assembleMonotoneEdges B cuts).out
  have hAdj := (assembleMonotoneEdges_edgeBetween B cuts e).mpr he
  have hValid := assembleMonotoneEdges_verified B cuts hGP hX hCuts
  have hInj := endpoints_injective P edges hValid.1 hValid.2.1
  have hExists : ∃ d : Dart (n+cuts.length), endpoints edges d = e := by
    rcases hAdj with h | h
    · exact physical_dart edges h
    · obtain ⟨d,hd⟩ := physical_dart edges h
      exact ⟨reverse d,by simp [endpoints_reverse,hd]⟩
  obtain ⟨d,hd⟩ := hExists
  exact ⟨d,hd,fun d' hd' => hInj (hd'.trans hd.symm)⟩

private def boundaryRowDart (cuts : List (Fin n × Fin n)) (u : Fin n) : Dart (n+cuts.length) :=
  ⟨u.val,by have := u.isLt; omega⟩

/-- Read the exterior dart directly by the vertex index of its boundary row. -/
def assembledExteriorDart (B : S.CyclicBoundary) (cuts : List (Fin n × Fin n)) (u : Fin n) :
    Dart (n+cuts.length) :=
  let forward := boundaryRowDart cuts u
  if (P.pt u).1 < (P.pt (B.next u)).1 then reverse forward else forward

theorem assembledExteriorDart_endpoints (B : S.CyclicBoundary) (cuts : List (Fin n × Fin n)) (u : Fin n) :
    endpoints (assembleMonotoneEdges B cuts).out (assembledExteriorDart B cuts u) = (B.next u,u) := by
  let edges := (assembleMonotoneEdges B cuts).out
  have hu : u.val < n+cuts.length := by have := u.isLt; omega
  have hRow : endpoints edges (boundaryRowDart cuts u) = rightward P (u,B.next u) := by
    have hList : edges.toList[u.val]'(by simpa using hu) = rightward P (u,B.next u) := by
      simp [edges,assembleMonotoneEdges_rows,List.getElem_append_left, u.isLt]
    simpa [endpoints,boundaryRowDart,hu] using hList
  change endpoints edges (assembledExteriorDart B cuts u) = _
  by_cases h : (P.pt u).1 < (P.pt (B.next u)).1
  · simp [assembledExteriorDart,h,endpoints_reverse,hRow,rightward]
  · simp [assembledExteriorDart,h,hRow,rightward]

theorem assembledExteriorDart_is_reversed_side (B : S.CyclicBoundary)
    (cuts : List (Fin n × Fin n)) (u : Fin n) :
    (endpoints (assembleMonotoneEdges B cuts).out (assembledExteriorDart B cuts u)).swap ∈ S.sides := by
  rw [assembledExteriorDart_endpoints]
  exact B.outgoing u

theorem assembleSweepMonotoneEdges_verified (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hNodup : (MonotoneStatus.prepareMonotoneDiagonals P B.next).out.Nodup)
    (hInterior : ∀ c ∈ (MonotoneStatus.prepareMonotoneDiagonals P B.next).out,
      openSegment ℝ (P.pt c.1) (P.pt c.2) ⊆ interior R)
    (hSeparate : ∀ c ∈ (MonotoneStatus.prepareMonotoneDiagonals P B.next).out,
      ∀ d ∈ (MonotoneStatus.prepareMonotoneDiagonals P B.next).out, c ≠ d →
      Disjoint (openSegment ℝ (P.pt c.1) (P.pt c.2)) (openSegment ℝ (P.pt d.1) (P.pt d.2))) :
    let edges := (assembleMonotoneEdges B (MonotoneStatus.prepareMonotoneDiagonals P B.next).out).out
    edges.toList.Nodup ∧ (∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) ∧
      Pilot.NoCrossing P edges.toList.toFinset :=
  assembleMonotoneEdges_verified B _ hGP hX
    ⟨hNodup,MonotoneStatus.prepareMonotoneDiagonals_endpoints_forward P B.next hX,hInterior,hSeparate⟩

end

end ConvexLean.PolygonVisibility.HalfEdge

