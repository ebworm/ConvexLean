import ConvexLean.QuadTriangleReports

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open EmptyTriangleDualRanks (ComparisonData DualRows)
open EmptyTriangleSparseLayer (emptyTriangles)
open Projection (EmptyTriangle GeneralPosition triangle orient_anchor_pos_iff)

noncomputable section

variable {n : Nat} {P : Input n}

def TriangleReport.nodes (t : TriangleReport n) : Finset (Fin n) := {t.a,t.b,t.c}

theorem TriangleReport.triangle_eq (P : Input n) (t : TriangleReport n) :
    triangle (P.pt t.a) (P.pt t.b) (P.pt t.c) = convexHull ℝ (pts P t.nodes) := by
  unfold triangle
  congr 1
  ext z
  simp [pts,TriangleReport.nodes,Set.image_insert_eq]

theorem TriangleReport.empty_congr (P : Input n) {t u : TriangleReport n} (he : t.nodes = u.nodes) :
    EmptyTriangle P t.a t.b t.c ↔ EmptyTriangle P u.a u.b u.c := by
  unfold EmptyTriangle
  rw [t.triangle_eq,u.triangle_eq,he]

theorem TriangleReport.Valid.distinct {t : TriangleReport n} (h : t.Valid P) :
    t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c :=
  ⟨fun he => h.1.ne (congrArg (fun i => (P.pt i).1) he),
    fun he => h.2.1.ne (congrArg (fun i => (P.pt i).1) he),
    fun he => h.2.2.1.ne (congrArg (slope (P.pt t.a) ∘ P.pt) he)⟩

private theorem least_of_valid {t : TriangleReport n} (h : t.Valid P) {v : Fin n}
    (hv : v ∈ t.nodes) (hNe : v ≠ t.a) : (P.pt t.a).1 < (P.pt v).1 := by
  rcases (by simpa [TriangleReport.nodes] using hv : v = t.a ∨ v = t.b ∨ v = t.c) with rfl | rfl | rfl
  · exact (hNe rfl).elim
  · exact h.1
  · exact h.2.1

theorem TriangleReport.Valid.unique {t u : TriangleReport n} (ht : t.Valid P) (hu : u.Valid P)
    (h : t.nodes = u.nodes) : t = u := by
  have hta : t.a ∈ u.nodes := h ▸ (by simp [TriangleReport.nodes] : t.a ∈ t.nodes)
  have hua : u.a ∈ t.nodes := h.symm ▸ (by simp [TriangleReport.nodes] : u.a ∈ u.nodes)
  have ha : t.a = u.a := by
    by_contra hNe
    exact (least_of_valid ht hua (fun he => hNe he.symm)).not_gt (least_of_valid hu hta hNe)
  obtain ⟨hab,hac,hbc⟩ := ht.distinct
  have htb : t.b ∈ u.nodes := h ▸ (by simp [TriangleReport.nodes] : t.b ∈ t.nodes)
  have htc : t.c ∈ u.nodes := h ▸ (by simp [TriangleReport.nodes] : t.c ∈ t.nodes)
  have hChoicesB : t.b = u.b ∨ t.b = u.c := by
    simpa [TriangleReport.nodes,← ha,hab.symm] using htb
  have hChoicesC : t.c = u.b ∨ t.c = u.c := by
    simpa [TriangleReport.nodes,← ha,hac.symm] using htc
  rcases hChoicesB with hb | hb <;> rcases hChoicesC with hc | hc
  · exact (hbc (hb.trans hc.symm)).elim
  · cases t; cases u; cases ha; cases hb; cases hc; rfl
  · exact (ht.2.2.1.not_gt (by simpa [← ha,← hb,← hc] using hu.2.2.1)).elim
  · exact (hbc (hb.trans hc.symm)).elim

private theorem valid_from_leftmost (hGP : GeneralPosition P) (t : TriangleReport n)
    (hab : (P.pt t.a).1 < (P.pt t.b).1) (hac : (P.pt t.a).1 < (P.pt t.c).1) (hbc : t.b ≠ t.c)
    (hEmpty : EmptyTriangle P t.a t.b t.c) : ∃ u : TriangleReport n, u.Valid P ∧ u.nodes = t.nodes := by
  have hTurn := hGP t.a t.b t.c (fun h => hab.ne (congrArg (fun i => (P.pt i).1) h))
    (fun h => hac.ne (congrArg (fun i => (P.pt i).1) h)) hbc
  rcases lt_or_gt_of_ne hTurn with hNeg | hPos
  · let u : TriangleReport n := ⟨t.a,t.c,t.b⟩
    have hNodes : u.nodes = t.nodes := by ext z; simp [u,TriangleReport.nodes,or_comm]
    have hSwap : 0 < orient (P.pt t.a) (P.pt t.c) (P.pt t.b) := by rw [orient_swap_last]; exact neg_pos.mpr hNeg
    exact ⟨u,⟨hac,hab,(orient_anchor_pos_iff hac hab).mp hSwap,(TriangleReport.empty_congr P hNodes).mpr hEmpty⟩,hNodes⟩
  · exact ⟨t,⟨hab,hac,(orient_anchor_pos_iff hab hac).mp hPos,hEmpty⟩,rfl⟩

theorem exists_valid_report (hx : Function.Injective fun i => (P.pt i).1) (hGP : GeneralPosition P)
    (t : TriangleReport n) (hab : t.a ≠ t.b) (hac : t.a ≠ t.c) (hbc : t.b ≠ t.c)
    (hEmpty : EmptyTriangle P t.a t.b t.c) : ∃ u : TriangleReport n, u.Valid P ∧ u.nodes = t.nodes := by
  rcases lt_or_gt_of_ne (fun h => hab (hx h)) with hAB | hBA
  · rcases lt_or_gt_of_ne (fun h => hac (hx h)) with hAC | hCA
    · exact valid_from_leftmost hGP t hAB hAC hbc hEmpty
    · let u : TriangleReport n := ⟨t.c,t.a,t.b⟩
      have he : u.nodes = t.nodes := by ext z; simp [u,TriangleReport.nodes,or_left_comm,or_comm]
      obtain ⟨v,hV,hVSet⟩ := valid_from_leftmost hGP u hCA (hCA.trans hAB) hab
        ((TriangleReport.empty_congr P he).mpr hEmpty)
      exact ⟨v,hV,hVSet.trans he⟩
  · rcases lt_or_gt_of_ne (fun h => hbc (hx h)) with hBC | hCB
    · let u : TriangleReport n := ⟨t.b,t.a,t.c⟩
      have he : u.nodes = t.nodes := by ext z; simp [u,TriangleReport.nodes,or_left_comm]
      obtain ⟨v,hV,hVSet⟩ := valid_from_leftmost hGP u hBA hBC hac ((TriangleReport.empty_congr P he).mpr hEmpty)
      exact ⟨v,hV,hVSet.trans he⟩
    · let u : TriangleReport n := ⟨t.c,t.b,t.a⟩
      have he : u.nodes = t.nodes := by ext z; simp [u,TriangleReport.nodes,or_left_comm,or_comm]
      obtain ⟨v,hV,hVSet⟩ := valid_from_leftmost hGP u hCB (hCB.trans hBA) hab.symm
        ((TriangleReport.empty_congr P he).mpr hEmpty)
      exact ⟨v,hV,hVSet.trans he⟩

/-- Each reported triangle contributes its third vertex to both directions
    of each diagonal. The later sum takes only the horizontal-forward cells. -/
def TriangleReport.incidences (t : TriangleReport n) : List (TriangleReport n) :=
  [t,⟨t.a,t.c,t.b⟩,⟨t.b,t.a,t.c⟩,⟨t.b,t.c,t.a⟩,⟨t.c,t.a,t.b⟩,⟨t.c,t.b,t.a⟩]

theorem TriangleReport.incidence_nodes {t u : TriangleReport n} (h : u ∈ t.incidences) : u.nodes = t.nodes := by
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    ext z <;> simp [nodes,or_left_comm,or_comm]

theorem TriangleReport.incidence_distinct {t u : TriangleReport n} (h : u ∈ t.incidences)
    (hab : t.a ≠ t.b) (hac : t.a ≠ t.c) (hbc : t.b ≠ t.c) : u.a ≠ u.b ∧ u.a ≠ u.c ∧ u.b ≠ u.c := by
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [ne_comm]

theorem TriangleReport.mem_incidence {t u : TriangleReport n} (h : u.nodes = t.nodes)
    (hab : u.a ≠ u.b) (hac : u.a ≠ u.c) (hbc : u.b ≠ u.c) : u ∈ t.incidences := by
  have ha : u.a ∈ t.nodes := h ▸ (by simp [nodes] : u.a ∈ u.nodes)
  have hb : u.b ∈ t.nodes := h ▸ (by simp [nodes] : u.b ∈ u.nodes)
  have hc : u.c ∈ t.nodes := h ▸ (by simp [nodes] : u.c ∈ u.nodes)
  rcases u with ⟨a,b,c⟩
  simp only [nodes,Finset.mem_insert,Finset.mem_singleton] at ha hb hc
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
    simp_all [incidences,ne_comm]

theorem TriangleReport.incidences_nodup (t : TriangleReport n)
    (hab : t.a ≠ t.b) (hac : t.a ≠ t.c) (hbc : t.b ≠ t.c) : t.incidences.Nodup := by
  rcases t with ⟨a,b,c⟩
  simp_all [incidences]

def flatIncidences (ts : List (TriangleReport n)) : Counted (List (TriangleReport n)) :=
  ⟨ts.flatMap TriangleReport.incidences,64*ts.length+4⟩

theorem flatIncidences_length (ts : List (TriangleReport n)) : (flatIncidences ts).out.length = 6*ts.length := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [flatIncidences,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    rw [ih,Nat.mul_succ]
    change 6+6*rest.length = 6*rest.length+6
    omega

theorem flatIncidences_complete (ts : List (TriangleReport n)) (hx : Function.Injective fun i => (P.pt i).1)
    (hGP : GeneralPosition P) (hReports : ∀ t, t ∈ ts ↔ t.Valid P) (u : TriangleReport n) :
    u ∈ (flatIncidences ts).out ↔ u.a ≠ u.b ∧ u.a ≠ u.c ∧ u.b ≠ u.c ∧ EmptyTriangle P u.a u.b u.c := by
  simp only [flatIncidences,List.mem_flatMap]
  constructor
  · rintro ⟨t,ht,hu⟩
    have hValid := (hReports t).mp ht
    obtain ⟨hab,hac,hbc⟩ := hValid.distinct
    obtain ⟨hab',hac',hbc'⟩ := TriangleReport.incidence_distinct hu hab hac hbc
    exact ⟨hab',hac',hbc',(TriangleReport.empty_congr P (TriangleReport.incidence_nodes hu)).mpr hValid.2.2.2⟩
  · rintro ⟨hab,hac,hbc,h⟩
    obtain ⟨t,ht,hNodes⟩ := exists_valid_report hx hGP u hab hac hbc h
    exact ⟨t,(hReports t).mpr ht,TriangleReport.mem_incidence hNodes.symm hab hac hbc⟩

theorem flatIncidences_nodup (ts : List (TriangleReport n)) (hNo : ts.Nodup)
    (hReports : ∀ t ∈ ts, t.Valid P) : (flatIncidences ts).out.Nodup := by
  rw [flatIncidences,List.nodup_flatMap]
  constructor
  · intro t ht
    obtain ⟨hab,hac,hbc⟩ := (hReports t ht).distinct
    exact t.incidences_nodup hab hac hbc
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij u hu hv
    have hI := hReports ts[i] (List.getElem_mem hi)
    have hJ := hReports ts[j] (List.getElem_mem hj)
    have hNe := List.pairwise_iff_getElem.mp hNo i j hi hj hij
    exact hNe (hI.unique hJ ((TriangleReport.incidence_nodes hu).symm.trans (TriangleReport.incidence_nodes hv)))

end
end ConvexLean.EmptyQuadIncidence
