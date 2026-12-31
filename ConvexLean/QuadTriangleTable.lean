import ConvexLean.QuadTriangleIncidence

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open EmptyTriangleDualRanks (ComparisonData DualRows)
open EmptyTriangleSparseLayer (emptyTriangles)
open Projection (EmptyTriangle GeneralPosition)

noncomputable section

variable {n : Nat} {P : Input n}

private def side (counts : Nat × Nat) (pos : Bool) : Nat := if pos then counts.1 else counts.2

private def insertSide (counts : Nat × Nat) (pos : Bool) : Nat × Nat :=
  if pos then (counts.1+1,counts.2) else (counts.1,counts.2+1)

private def contributes (d : ComparisonData P) (a b : Fin n) (pos : Bool) (t : TriangleReport n) : Bool :=
  decide (t.a = a ∧ t.b = b ∧ d.turn t.a t.b t.c = pos)

private def record (d : ComparisonData P) (t : TriangleReport n) (counts : PartnerTable n) : PartnerTable n :=
  let row := counts.get t.a
  let cell := row.get t.b
  counts.set t.a (row.set t.b (insertSide cell (d.turn t.a t.b t.c)))

private theorem read_record (d : ComparisonData P) (t : TriangleReport n) (counts : PartnerTable n)
    (a b : Fin n) (pos : Bool) :
    side ((record d t counts).get a |>.get b) pos =
      side (counts.get a |>.get b) pos + if contributes d a b pos t then 1 else 0 := by
  by_cases ha : t.a = a
  · by_cases hb : t.b = b
    · have he : side ((record d t counts).get a |>.get b) pos =
          side (insertSide (counts.get a |>.get b) (d.turn t.a t.b t.c)) pos := by
        rw [← ha,← hb]
        change side ((counts.set t.a ((counts.get t.a).set t.b
          (insertSide (counts.get t.a |>.get t.b) (d.turn t.a t.b t.c))))[t.a.val][t.b.val]) pos = _
        simp
      rw [he]
      rw [← ha,← hb]
      cases hTurn : d.turn t.a t.b t.c <;> cases pos <;> simp [insertSide,side,contributes,hTurn]
    · have hIdx : t.b.val ≠ b.val := fun he => hb (Fin.ext he)
      rw [← ha]
      change side ((counts.set t.a ((counts.get t.a).set t.b
        (insertSide (counts.get t.a |>.get t.b) (d.turn t.a t.b t.c))))[t.a.val][b.val]) pos = _
      rw [Vector.getElem_set_self,Vector.getElem_set_ne t.b.isLt b.isLt hIdx]
      simp [contributes,hb]
      rfl
  · have hIdx : t.a.val ≠ a.val := fun he => ha (Fin.ext he)
    change side ((counts.set t.a ((counts.get t.a).set t.b
      (insertSide (counts.get t.a |>.get t.b) (d.turn t.a t.b t.c))))[a.val][b.val]) pos = _
    rw [Vector.getElem_set_ne t.a.isLt a.isLt hIdx]
    simp [contributes,ha]
    rfl

private def scanPartnerTable (d : ComparisonData P) : List (TriangleReport n) → PartnerTable n → Counted (PartnerTable n)
  | [], counts => ⟨counts,4⟩
  | t :: ts, counts =>
    let rest := scanPartnerTable d ts (record d t counts)
    ⟨rest.out,rest.steps+48⟩

private theorem scanPartnerTable_steps (d : ComparisonData P) (reports : List (TriangleReport n)) (counts : PartnerTable n) :
    (scanPartnerTable d reports counts).steps = 48*reports.length+4 := by
  induction reports generalizing counts with
  | nil => rfl
  | cons t rest ih => simp [scanPartnerTable,ih,Nat.mul_succ]

private theorem scanPartnerTable_read (d : ComparisonData P) (reports : List (TriangleReport n))
    (counts : PartnerTable n) (a b : Fin n) (pos : Bool) :
    side ((scanPartnerTable d reports counts).out.get a |>.get b) pos =
      side (counts.get a |>.get b) pos+(reports.filter (contributes d a b pos)).length := by
  induction reports generalizing counts with
  | nil => simp [scanPartnerTable]
  | cons t rest ih =>
    simp only [scanPartnerTable,ih,read_record,List.filter_cons]
    cases contributes d a b pos t <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem mappedThird_nodup (d : ComparisonData P) (a b : Fin n) (pos : Bool)
    (reports : List (TriangleReport n)) (hNo : reports.Nodup) :
    ((reports.filter (contributes d a b pos)).map TriangleReport.c).Nodup := by
  induction reports with
  | nil => simp
  | cons t tail ih =>
    obtain ⟨hNot,hTail⟩ := List.nodup_cons.mp hNo
    have hRest := ih hTail
    cases he : contributes d a b pos t
    · simpa [he] using hRest
    · simp only [List.filter_cons,he,ite_true,List.map_cons,List.nodup_cons]
      refine ⟨fun h => ?_,hRest⟩
      obtain ⟨u,hu,hThird⟩ := List.mem_map.mp h
      obtain ⟨huTail,huKey⟩ := List.mem_filter.mp hu
      have hT := of_decide_eq_true he
      have hU := of_decide_eq_true huKey
      have hEq : u = t := by
        cases u
        cases t
        simpa only [TriangleReport.mk.injEq] using
          And.intro (hU.1.trans hT.1.symm) (And.intro (hU.2.1.trans hT.2.1.symm) hThird)
      exact hNot (hEq ▸ huTail)

private theorem sign_partner (d : ComparisonData P) (hGP : GeneralPosition P)
    (u : TriangleReport n) (pos : Bool) (hu : u.a ≠ u.b ∧ u.a ≠ u.c ∧ u.b ≠ u.c ∧ EmptyTriangle P u.a u.b u.c) :
    d.turn u.a u.b u.c = pos ↔ Partner P pos u.a u.b u.c := by
  cases pos
  · simp only [Partner,Bool.false_eq_true,ite_false,hu.2.2.2,and_true]
    have h := d.turn_correct u.a u.b u.c
    have hNe := hGP u.a u.b u.c hu.1 hu.2.1 hu.2.2.1
    rcases lt_or_gt_of_ne hNe with hneg | hpos
    · simp [Bool.eq_false_iff,h,hneg,hneg.not_gt]
    · simp [Bool.eq_false_iff,h,hpos,hpos.not_gt]
  · simp [Partner,hu.2.2.2,d.turn_correct]

private theorem partner_distinct (u : TriangleReport n) (pos : Bool) (h : Partner P pos u.a u.b u.c) :
    u.a ≠ u.b ∧ u.a ≠ u.c ∧ u.b ≠ u.c := by
  have hNe : orient (P.pt u.a) (P.pt u.b) (P.pt u.c) ≠ 0 := by
    cases pos
    · exact (show orient (P.pt u.a) (P.pt u.b) (P.pt u.c) < 0 from h.1).ne
    · exact (show 0 < orient (P.pt u.a) (P.pt u.b) (P.pt u.c) from h.1).ne'
  refine ⟨?_,?_,?_⟩ <;> intro he <;> apply hNe <;> simp [orient,he,mul_comm]

private theorem mappedThird_exact (d : ComparisonData P) (hGP : GeneralPosition P) (a b : Fin n) (pos : Bool)
    (reports : List (TriangleReport n))
    (hReports : ∀ u, u ∈ reports ↔ u.a ≠ u.b ∧ u.a ≠ u.c ∧ u.b ≠ u.c ∧ EmptyTriangle P u.a u.b u.c) :
    ((reports.filter (contributes d a b pos)).map TriangleReport.c).toFinset = partners P pos a b := by
  ext c
  rw [List.mem_toFinset,List.mem_map,mem_partners]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨hu,hkey⟩ := List.mem_filter.mp hu
    obtain ⟨ha,hb,hSide⟩ := of_decide_eq_true hkey
    simpa [ha,hb] using (sign_partner d hGP u pos ((hReports u).mp hu)).mp hSide
  · intro h
    let u : TriangleReport n := ⟨a,b,c⟩
    obtain ⟨hab,hac,hbc⟩ := partner_distinct u pos h
    have hu := (hReports u).mpr ⟨hab,hac,hbc,h.2⟩
    have hSide := (sign_partner d hGP u pos ((hReports u).mp hu)).mpr h
    exact ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true ⟨rfl,rfl,hSide⟩⟩,rfl⟩

private def emptyPartnerTable (n : Nat) : PartnerTable n :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => (0,0)

def trianglePartnerTable (d : ComparisonData P) (rows : Fin n → List (Fin n)) : Counted (PartnerTable n) :=
  let triangles := trianglesFromRows d rows (List.finRange n)
  let incidences := flatIncidences triangles.out
  let result := scanPartnerTable d incidences.out (emptyPartnerTable n)
  ⟨result.out,triangles.steps+incidences.steps+result.steps+12*n*n+8⟩

theorem trianglePartnerTable_correct (d : ComparisonData P) (D : DualRows P) (hGP : GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) : (trianglePartnerTable d D.row).out.Models P := by
  let triangles := (trianglesFromRows d D.row (List.finRange n)).out
  let incidences := (flatIncidences triangles).out
  have hTriangles := trianglesFromRows_exact d D hGP
  have hNo := flatIncidences_nodup triangles (trianglesFromRows_nodup d D hGP) (fun t ht => (hTriangles t).mp ht)
  have hReports := flatIncidences_complete triangles hx hGP hTriangles
  intro a b _
  have hSide (pos : Bool) :
      side ((trianglePartnerTable d D.row).out.get a |>.get b) pos = (partners P pos a b).card := by
    have hn := mappedThird_nodup d a b pos incidences hNo
    have he := congrArg Finset.card (mappedThird_exact d hGP a b pos incidences hReports)
    rw [List.toFinset_card_of_nodup hn,List.length_map] at he
    change side ((scanPartnerTable d incidences (emptyPartnerTable n)).out.get a |>.get b) pos = _
    rw [scanPartnerTable_read]
    have hZero : side ((emptyPartnerTable n).get a |>.get b) pos = 0 := by
      change side ((emptyPartnerTable n)[a.val][b.val]) pos = 0
      cases pos <;> simp [emptyPartnerTable,side]
    rw [hZero,Nat.zero_add]
    exact he
  exact Prod.ext (hSide true) (hSide false)

theorem trianglePartnerTable_rate (d : ComparisonData P) (D : DualRows P) (hGP : GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (trianglePartnerTable d D.row).steps ≤ 504*(emptyTriangles P).card+100*n*n+48*n+20 := by
  let reports := trianglesFromRows d D.row (List.finRange n)
  obtain ⟨hN,hWork⟩ := trianglesFromRows_rate d D hGP hx
  change reports.out.length = _ at hN
  change reports.steps ≤ _ at hWork
  change reports.steps+(flatIncidences reports.out).steps+
    (scanPartnerTable d (flatIncidences reports.out).out (emptyPartnerTable n)).steps+12*n*n+8 ≤ _
  rw [scanPartnerTable_steps,flatIncidences_length]
  change reports.steps+(64*reports.out.length+4)+(48*(6*reports.out.length)+4)+12*n*n+8 ≤ _
  rw [Nat.add_mul, Nat.mul_assoc] at hWork
  simp only [Nat.mul_assoc 12 n n,Nat.mul_assoc 100 n n]
  omega

end
end ConvexLean.EmptyQuadIncidence
