import ConvexLean.PolygonFunnelCycleWinding

/-! Reversing the direction of a trace reverses its signed winding and
exchanges its left and right sides. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped BigOperators

noncomputable section

variable {n : ℕ} {P : Input n}

private def flipEdge : (Fin n × Fin n) ↪ Fin n × Fin n :=
  (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

private theorem flipEdge_apply (e : Fin n × Fin n) : flipEdge e = (e.2,e.1) := rfl

/-- Reverse each edge of the trace and preserve its incidences. -/
def Trace.reversed (K : Trace n) : Trace n where
  edges := K.edges.map flipEdge
  distinct := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    exact (K.distinct _ hf).symm
  incident := by
    intro v hAt
    obtain ⟨e,he,hEnds⟩ := hAt
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨a,b,hA,hB,hInc⟩ := K.incident v ⟨f,hf,hEnds.symm⟩
    refine ⟨b,a,Finset.mem_map.mpr ⟨(v,b),hB,rfl⟩,Finset.mem_map.mpr ⟨(a,v),hA,rfl⟩,?_⟩
    intro e he hEnd
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    rcases hInc f hf hEnd.symm with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem Trace.mem_reversed (K : Trace n) {a b : Fin n} :
    (b,a) ∈ K.reversed.edges ↔ (a,b) ∈ K.edges := by
  change (b,a) ∈ K.edges.map flipEdge ↔ _
  exact Finset.mem_map_equiv (f := Equiv.prodComm (Fin n) (Fin n))

theorem Trace.reversed_support (K : Trace n) : K.reversed.support P = K.support P := by
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,he,hx⟩
    exact ⟨(b,a),K.mem_reversed.mp he,by simpa only [segment_symm ℝ (P.pt b) (P.pt a)] using hx⟩
  · rintro ⟨⟨a,b⟩,he,hx⟩
    exact ⟨(b,a),K.mem_reversed.mpr he,by simpa only [segment_symm ℝ (P.pt b) (P.pt a)] using hx⟩

private theorem edgeWeight_flip {a b : Point} (hDx : b.1 ≠ a.1) (z : Point) :
    edgeWeight b a z = -edgeWeight a b z := by
  have hHeight : height b a z.1 = height a b z.1 := by
    have hMul := slope_mul_dx (a := a) (b := b) hDx
    unfold height
    rw [← slope_symm a b]
    linear_combination -hMul
  unfold edgeWeight
  rw [hHeight]
  split
  · ring
  · simp

/-- The winding at every point changes sign upon reversal. -/
theorem Trace.reversed_winding (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    (z : Point) : K.reversed.winding P z = -K.winding P z := by
  unfold Trace.winding
  change (∑ e ∈ K.edges.map flipEdge, edgeWeight (P.pt e.1) (P.pt e.2) z) = _
  rw [Finset.sum_map,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e he => edgeWeight_flip (fun h => K.distinct e he (hX h.symm)) z

end

end ConvexLean.PolygonVisibility.PolygonWinding
