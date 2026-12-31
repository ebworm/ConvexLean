import ConvexLean.PolygonWinding
import ConvexLean.PolygonVisibilityTest
import ConvexLean.VisibilityParentRuns

/-! The directed loop made from a boundary arc and its closing chord. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal (BoundaryOrder advance)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private def rankCutEdges (lo hi : Fin n) : Finset (Fin n × Fin n) :=
  insert (hi,lo) ((Finset.univ.filter fun i : Fin n => lo ≤ i ∧ i < hi).image fun i => (i,advance i))

private theorem rankCutEdges_mem {lo hi : Fin n} {e : Fin n × Fin n} :
    e ∈ rankCutEdges lo hi ↔ e = (hi,lo) ∨ (lo ≤ e.1 ∧ e.1 < hi ∧ e.2 = advance e.1) := by
  simp only [rankCutEdges,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (h | ⟨i,⟨h₁,h₂⟩,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h₁,h₂,rfl⟩
  · rintro (h | ⟨h₁,h₂,h₃⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e.1,⟨h₁,h₂⟩,Prod.ext rfl h₃.symm⟩

private theorem advance_val_given_lt {u v : Fin n} (h : u < v) : (advance u).val = u.val+1 :=
  Nat.mod_eq_of_lt ((Nat.succ_le_of_lt (show u.val < v.val from h)).trans_lt v.isLt)

private theorem advance_le {u v : Fin n} (h : u < v) : advance u ≤ v := by
  change (advance u).val ≤ v.val
  rw [advance_val_given_lt h]
  exact Nat.succ_le_of_lt h

private theorem rankCutEdges_endpoints {lo hi : Fin n} (h : lo < hi) {e : Fin n × Fin n}
    (he : e ∈ rankCutEdges lo hi) :
    (lo ≤ e.1 ∧ e.1 ≤ hi) ∧ (lo ≤ e.2 ∧ e.2 ≤ hi) := by
  rcases rankCutEdges_mem.mp he with rfl | ⟨hla,hh,hr⟩
  · exact ⟨⟨h.le,le_rfl⟩,⟨le_rfl,h.le⟩⟩
  · have hStep : e.1 ≤ advance e.1 := by
      change e.1.val ≤ (advance e.1).val
      rw [advance_val_given_lt hh]
      exact Nat.le_succ _
    rw [hr]
    exact ⟨⟨hla,hh.le⟩,⟨hla.trans hStep,advance_le hh⟩⟩

private def rankCut (lo hi : Fin n) (h : lo < hi) : Trace n where
  edges := rankCutEdges lo hi
  distinct := by
    intro e he
    rcases rankCutEdges_mem.mp he with rfl | ⟨_,hh,hr⟩
    · exact h.ne'
    · rw [hr]
      intro hEqual
      have hVal := congrArg Fin.val hEqual
      rw [advance_val_given_lt hh] at hVal
      omega
  incident := by
    intro p hp
    obtain ⟨e,he,hep⟩ := hp
    have hRange : lo ≤ p ∧ p ≤ hi := by
      rcases hep with hEq | hEq
      · exact hEq ▸ (rankCutEdges_endpoints h he).1
      · exact hEq ▸ (rankCutEdges_endpoints h he).2
    have hPrev {x : Fin n} (hx : lo < x) (hx' : x ≤ hi) :
        ∃ z, lo ≤ z ∧ z < hi ∧ advance z = x := by
      let z : Fin n := ⟨x.val-1,(Nat.sub_le _ _).trans_lt x.isLt⟩
      have hlo : lo.val < x.val := hx
      have hhi : x.val ≤ hi.val := hx'
      have hZLo : lo ≤ z := by change lo.val ≤ x.val-1; omega
      have hZHi : z < hi := by change x.val-1 < hi.val; omega
      refine ⟨z,hZLo,hZHi,Fin.ext ?_⟩
      rw [advance_val_given_lt hZHi]
      change x.val-1+1 = x.val
      omega
    have hUniqueIn {u v : Fin n} (hu : u < hi) (hv : v < hi)
        (heq : advance u = advance v) : u = v := by
      have hVal := congrArg Fin.val heq
      rw [advance_val_given_lt hu,advance_val_given_lt hv] at hVal
      exact Fin.ext (Nat.succ.inj hVal)
    by_cases hpLo : p = lo
    · subst p
      refine ⟨hi,advance lo,rankCutEdges_mem.mpr (Or.inl rfl),
        rankCutEdges_mem.mpr (Or.inr ⟨le_rfl,h,rfl⟩),?_⟩
      intro f hf hEnds
      rcases rankCutEdges_mem.mp hf with rfl | ⟨hLo,hHi,hSucc⟩
      · exact Or.inl rfl
      · rcases hEnds with heq | heq
        · exact Or.inr (Prod.ext heq (hSucc.trans (congrArg advance heq)))
        · have hFirst : lo.val ≤ f.1.val := hLo
          have hStep := congrArg Fin.val (hSucc.symm.trans heq)
          rw [advance_val_given_lt hHi] at hStep
          exact (by omega : False).elim
    · have hLo : lo < p := lt_of_le_of_ne hRange.1 (Ne.symm hpLo)
      obtain ⟨a,haLo,haHi,ha⟩ := hPrev hLo hRange.2
      have hA : (a,p) ∈ rankCutEdges lo hi := rankCutEdges_mem.mpr (Or.inr ⟨haLo,haHi,ha.symm⟩)
      by_cases hpHi : p = hi
      · subst hi
        refine ⟨a,lo,hA,rankCutEdges_mem.mpr (Or.inl rfl),?_⟩
        intro f hf hEnds
        rcases rankCutEdges_mem.mp hf with rfl | ⟨_,hHi,hSucc⟩
        · exact Or.inr rfl
        · rcases hEnds with heq | heq
          · exact (hHi.ne heq).elim
          · have hFirst := hUniqueIn hHi haHi (hSucc.symm.trans (heq.trans ha.symm))
            exact Or.inl (Prod.ext hFirst heq)
      · have hHi := lt_of_le_of_ne hRange.2 hpHi
        refine ⟨a,advance p,hA,rankCutEdges_mem.mpr (Or.inr ⟨hLo.le,hHi,rfl⟩),?_⟩
        intro f hf hEnds
        rcases rankCutEdges_mem.mp hf with rfl | ⟨_,hFHi,hSucc⟩
        · exact (hEnds.elim (fun hEq => hpHi hEq.symm) (fun hEq => hpLo hEq.symm)).elim
        · rcases hEnds with heq | heq
          · exact Or.inr (Prod.ext heq (hSucc.trans (congrArg advance heq)))
          · have hFirst := hUniqueIn hFHi haHi (hSucc.symm.trans (heq.trans ha.symm))
            exact Or.inl (Prod.ext hFirst heq)

private def pairRelabel (order : Fin n ≃ Fin n) (e : Fin n × Fin n) := (order e.1,order e.2)

private def Trace.relabel (K : Trace n) (order : Fin n ≃ Fin n) : Trace n where
  edges := K.edges.image (pairRelabel order)
  distinct := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact fun h => K.distinct f hf (order.injective h)
  incident := by
    intro p hp
    let z := order.symm p
    have hz : order z = p := order.apply_symm_apply p
    have hp' : ∃ e ∈ K.edges, e.1 = z ∨ e.2 = z := by
      obtain ⟨e,he,hEnds⟩ := hp
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      exact ⟨f,hf,hEnds.imp (fun h => order.injective (h.trans hz.symm))
        (fun h => order.injective (h.trans hz.symm))⟩
    obtain ⟨a,b,ha,hb,hOnly⟩ := K.incident z hp'
    refine ⟨order a,order b, ?_,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨(a,z),ha,Prod.ext rfl hz⟩
    · exact Finset.mem_image.mpr ⟨(z,b),hb,Prod.ext hz rfl⟩
    · intro e he hEnds
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      have hEnds' : f.1 = z ∨ f.2 = z := hEnds.imp
        (fun h => order.injective (h.trans hz.symm)) (fun h => order.injective (h.trans hz.symm))
      rcases hOnly f hf hEnds' with rfl | rfl
      · exact Or.inl (Prod.ext rfl hz)
      · exact Or.inr (Prod.ext hz rfl)

/-- Follow one consecutive boundary arc from `lo` to `hi`, then close by the reverse chord. -/
def cutTrace (C : BoundaryOrder n) (root lo hi : Fin n) (h : lo < hi) : Trace n :=
  (rankCut lo hi h).relabel (C.fromRoot root)

theorem cutTrace_edge (C : BoundaryOrder n) (root lo hi : Fin n) (h : lo < hi) {e : Fin n × Fin n}
    (he : e ∈ (cutTrace C root lo hi h).edges) :
    e = (C.fromRoot root hi,C.fromRoot root lo) ∨ (∃ p, e = (p,C.next p)) := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  rcases rankCutEdges_mem.mp hf with rfl | ⟨_,_,he⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨C.fromRoot root f.1,Prod.ext rfl ?_⟩
    change C.fromRoot root f.2 = _
    rw [he,C.advances]

theorem cutTrace_visits_only_interval (C : BoundaryOrder n) (root lo hi : Fin n) (h : lo < hi)
    {e : Fin n × Fin n} (he : e ∈ (cutTrace C root lo hi h).edges) :
    (lo ≤ (C.fromRoot root).symm e.1 ∧ (C.fromRoot root).symm e.1 ≤ hi) ∧
      (lo ≤ (C.fromRoot root).symm e.2 ∧ (C.fromRoot root).symm e.2 ≤ hi) := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  simpa [pairRelabel] using rankCutEdges_endpoints h hf

theorem cutTrace_outgoing (C : BoundaryOrder n) (root lo hi : Fin n) (h : lo < hi)
    {i : Fin n} (hlo : lo ≤ i) (hhi : i < hi) :
    (C.fromRoot root i,C.next (C.fromRoot root i)) ∈ (cutTrace C root lo hi h).edges := by
  apply Finset.mem_image.mpr
  exact ⟨(i,advance i),rankCutEdges_mem.mpr (Or.inr ⟨hlo,hhi,rfl⟩),
    Prod.ext rfl (C.advances root i).symm⟩

theorem cutTrace_incoming (C : BoundaryOrder n) (root lo hi : Fin n) (h : lo < hi)
    {i : Fin n} (hlo : lo < i) (hhi : i ≤ hi) :
    ∃ j, (C.fromRoot root j,C.fromRoot root i) ∈ (cutTrace C root lo hi h).edges ∧
      C.next (C.fromRoot root j) = C.fromRoot root i := by
  let j : Fin n := ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩
  have hloVal : lo.val < i.val := hlo
  have hhiVal : i.val ≤ hi.val := hhi
  have hjlo : lo ≤ j := by change lo.val ≤ i.val-1; omega
  have hjhi : j < hi := by change i.val-1 < hi.val; omega
  have he : advance j = i := by
    apply Fin.ext
    rw [advance_val_given_lt hjhi]
    change i.val-1+1 = i.val
    omega
  have hNext : C.next (C.fromRoot root j) = C.fromRoot root i := by rw [C.advances,he]
  exact ⟨j,hNext ▸ cutTrace_outgoing C root lo hi h hjlo hjhi,hNext⟩

theorem cutTrace_endpoints_not_adjacent (C : BoundaryOrder n) (root lo hi : Fin n)
    {j k : Fin n} (hlo : lo < j) (hhi : j < hi) (hk : k < lo ∨ hi < k) :
    C.next (C.fromRoot root lo) ≠ C.fromRoot root hi ∧
      C.next (C.fromRoot root hi) ≠ C.fromRoot root lo := by
  constructor
  · rw [C.advances]
    intro h
    have he := congrArg Fin.val ((C.fromRoot root).injective h)
    rw [advance_val_given_lt (hlo.trans hhi)] at he
    have h₁ : lo.val < j.val := hlo
    have h₂ : j.val < hi.val := hhi
    omega
  · rw [C.advances]
    intro h
    have he := congrArg Fin.val ((C.fromRoot root).injective h)
    change (hi.val+1)%n = lo.val at he
    have hhi' : hi.val < n := hi.isLt
    have hlo' : lo.val < hi.val := hlo.trans hhi
    by_cases hSmall : hi.val+1 < n
    · rw [Nat.mod_eq_of_lt hSmall] at he
      omega
    · have hWrap : hi.val+1 = n := by omega
      rw [hWrap,Nat.mod_self] at he
      rcases hk with hk | hk
      · have h : k.val < lo.val := hk
        omega
      · have h : hi.val < k.val := hk
        have hK := k.isLt
        omega

end
end ConvexLean.PolygonVisibility.PolygonWinding
