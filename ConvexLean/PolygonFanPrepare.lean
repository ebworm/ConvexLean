import ConvexLean.PolygonFanWords
import ConvexLean.CutBuckets
import Mathlib.Data.Fintype.Prod

/-! Bucket an already reported visibility list into sorted rightward fans. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open CutSchedule (bucket bucket_get scatter_steps arrange arrange_out arrange_perm)
open Projection (RightVertex terrainPoint project)
open scoped BigOperators

noncomputable section

namespace FanPrepare

variable {n : ℕ} {P : Input n} {R : Set Point}

private def root (f : SideSlope) : ℝ := -f.constant / f.coefficient

private theorem eval_root (f : SideSlope) (s : ℝ) : f.eval s = f.coefficient*(s-root f) := by
  unfold SideSlope.eval root
  field_simp [f.nonzero]
  ring

private theorem half_ge (f : SideSlope) (h : 0 < f.coefficient) (s : ℝ) :
    s ∈ f.half ↔ root f ≤ s := by
  change 0 ≤ f.eval s ↔ _
  rw [eval_root,mul_nonneg_iff_of_pos_left h,sub_nonneg]

private theorem half_le (f : SideSlope) (h : f.coefficient < 0) (s : ℝ) :
    s ∈ f.half ↔ s ≤ root f := by
  have h' : 0 < -f.coefficient := neg_pos.mpr h
  have he : f.eval s = -f.coefficient*(root f-s) := by rw [eval_root]; ring
  change 0 ≤ f.eval s ↔ _
  rw [he,mul_nonneg_iff_of_pos_left h',sub_nonneg]

def overlap (W : WedgeSlopes) : Bool :=
  let a := decide (0 < W.incoming.coefficient)
  let b := decide (0 < W.outgoing.coefficient)
  if a = b then true
  else if a then decide (root W.incoming ≤ root W.outgoing)
  else decide (root W.outgoing ≤ root W.incoming)

theorem overlap_spec (W : WedgeSlopes) : overlap W = true ↔ (W.incoming.half ∩ W.outgoing.half).Nonempty := by
  by_cases ha : 0 < W.incoming.coefficient <;> by_cases hb : 0 < W.outgoing.coefficient
  · simp [overlap,ha,hb]
    exact ⟨max (root W.incoming) (root W.outgoing),
      (half_ge _ ha _).mpr (le_max_left ..),(half_ge _ hb _).mpr (le_max_right ..)⟩
  · have hbn : W.outgoing.coefficient < 0 := lt_of_le_of_ne (le_of_not_gt hb) W.outgoing.nonzero
    simp only [overlap,ha,hb,decide_true,decide_false,Bool.true_eq_false,ite_false,ite_true,decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨root W.incoming,(half_ge _ ha _).mpr le_rfl,(half_le _ hbn _).mpr h⟩
    · rintro ⟨s,hi,ho⟩
      exact ((half_ge _ ha _).mp hi).trans ((half_le _ hbn _).mp ho)
  · have han : W.incoming.coefficient < 0 := lt_of_le_of_ne (le_of_not_gt ha) W.incoming.nonzero
    simp only [overlap,ha,hb,decide_true,decide_false,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨root W.outgoing,(half_le _ han _).mpr h,(half_ge _ hb _).mpr le_rfl⟩
    · rintro ⟨s,hi,ho⟩
      exact ((half_ge _ hb _).mp ho).trans ((half_le _ han _).mp hi)
  · have han : W.incoming.coefficient < 0 := lt_of_le_of_ne (le_of_not_gt ha) W.incoming.nonzero
    have hbn : W.outgoing.coefficient < 0 := lt_of_le_of_ne (le_of_not_gt hb) W.outgoing.nonzero
    simp [overlap,ha,hb]
    exact ⟨min (root W.incoming) (root W.outgoing),
      (half_le _ han _).mpr (min_le_left ..),(half_le _ hbn _).mpr (min_le_right ..)⟩

def band (W : WedgeSlopes) (s : ℝ) : Bool :=
  if W.convex || overlap W then false else decide (W.incoming.eval s < 0)

theorem band_mem (W : WedgeSlopes) {s : ℝ} (hs : s ∈ W.closedAngle) : s ∈ W.band (band W s) := by
  by_cases h : W.convex = true ∨ (W.incoming.half ∩ W.outgoing.half).Nonempty
  · have hR : (W.convex || overlap W) = true := by
      rw [Bool.or_eq_true]
      exact h.imp id (overlap_spec W).mpr
    simpa [band,hR,WedgeSlopes.band,h] using hs
  · have hR : (W.convex || overlap W) ≠ true := fun he =>
      h ((show W.convex = true ∨ overlap W = true by simpa only [Bool.or_eq_true] using he).imp
        id (overlap_spec W).mp)
    have hc : W.convex ≠ true := fun he => h (Or.inl he)
    have hFull : s ∈ W.incoming.half ∨ s ∈ W.outgoing.half := by
      simpa [WedgeSlopes.closedAngle,hc] using hs
    by_cases hNeg : W.incoming.eval s < 0
    · have ho : s ∈ W.outgoing.half := hFull.resolve_left (fun hh => (not_le_of_gt hNeg) hh)
      simpa [band,hR,WedgeSlopes.band,h,hNeg] using ho
    · have hi : s ∈ W.incoming.half := le_of_not_gt hNeg
      simpa [band,hR,WedgeSlopes.band,h,hNeg] using hi

structure Reports (P : Input n) (R : Set Point) where
  edges : List (Fin n × Fin n)
  nodup : edges.Nodup
  canonical : ∀ e ∈ edges, (P.pt e.1).1 < (P.pt e.2).1
  visible : ∀ e ∈ edges, Sees R (P.pt e.1) (P.pt e.2)

def Reports.Complete (rep : Reports P R) : Prop :=
  ∀ {a b}, (P.pt a).1 < (P.pt b).1 → Sees R (P.pt a) (P.pt b) → (a,b) ∈ rep.edges

structure Entry (n : ℕ) where
  edge : Fin n × Fin n
  side : Bool
  projected : Point
  deriving DecidableEq

def Entry.key (e : Entry n) : ℕ := 2*e.edge.1.val + e.side.toNat

def key (p : Fin n) (j : Bool) : ℕ := 2*p.val + j.toNat

theorem key_lt (p : Fin n) (j : Bool) : key p j < 2*n := by
  have hp := p.isLt
  have hj := Bool.toNat_lt j
  unfold key
  omega

theorem key_eq {p q : Fin n} {j k : Bool} : key p j = key q k ↔ p = q ∧ j = k := by
  constructor
  · intro h
    have hj := Bool.toNat_lt j
    have hk := Bool.toNat_lt k
    unfold key at h
    have hp : p.val = q.val := by omega
    have hb : j.toNat = k.toNat := by omega
    refine ⟨Fin.ext hp,?_⟩
    cases j <;> cases k <;> simp at hb ⊢
  · rintro ⟨rfl,rfl⟩
    rfl

def keyEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2*n) :=
  Equiv.ofBijective (fun e => ⟨key e.1 e.2,key_lt e.1 e.2⟩) ⟨
    (fun _ _ he => Prod.ext (key_eq.mp (congrArg Fin.val he)).1 (key_eq.mp (congrArg Fin.val he)).2),by
      intro i
      let p : Fin n := ⟨i.val/2,by have := i.isLt; omega⟩
      let j := decide (i.val%2 = 1)
      refine ⟨(p,j),Fin.ext ?_⟩
      change 2*(i.val/2)+j.toNat = i.val
      by_cases h : i.val%2 = 1 <;> simp only [j,h,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega⟩

def encode (F : FanModel P R) (e : Fin n × Fin n) : Entry n :=
  let point := project (P.pt e.1) (P.pt e.2)
  let W := (F.angle e.1).wedge F.horizontal F.generalPosition
  ⟨e,band W point.1,point⟩

theorem encode_part (F : FanModel P R) (rep : Reports P R) {e : Fin n × Fin n} (he : e ∈ rep.edges) :
    (⟨e.2,rep.canonical e he⟩ : RightVertex P e.1) ∈ F.part e.1 (encode F e).side := by
  refine ⟨rep.visible e he,?_⟩
  exact band_mem _ ((F.angle e.1).visible_direction F.horizontal F.generalPosition
    (rep.canonical e he) (rep.visible e he))

def slopeLE (a b : Entry n) : Bool := decide (a.projected.1 ≤ b.projected.1)

def ordered (F : FanModel P R) (edges : List (Fin n × Fin n)) : Counted (List (Entry n)) :=
  Cost.sort slopeLE 4 (edges.map (encode F))

def prepare (F : FanModel P R) (edges : List (Fin n × Fin n)) : Counted (Array (List (Entry n))) :=
  let positions := ordered F edges
  let buckets := bucket (2*n) Entry.key positions.out
  ⟨buckets.out,positions.steps+buckets.steps+112*edges.length+8⟩

def row (F : FanModel P R) (edges : List (Fin n × Fin n)) (p : Fin n) (j : Bool) : List (Entry n) :=
  (prepare F edges).out.getD (key p j) []

structure PreparedFans (F : FanModel P R) (rep : Reports P R) where
  buckets : Array (List (Entry n))
  correct : buckets = (prepare F rep.edges).out

def prepareFans (F : FanModel P R) (rep : Reports P R) : Counted (PreparedFans F rep) :=
  let q := prepare F rep.edges
  ⟨⟨q.out,rfl⟩,q.steps⟩

def PreparedFans.row {F : FanModel P R} {rep : Reports P R} (A : PreparedFans F rep)
    (p : Fin n) (j : Bool) : List (Entry n) := A.buckets.getD (key p j) []

theorem PreparedFans.row_eq {F : FanModel P R} {rep : Reports P R} (A : PreparedFans F rep)
    (p : Fin n) (j : Bool) : A.row p j = FanPrepare.row F rep.edges p j :=
  congrArg (fun a => a.getD (key p j) []) A.correct

theorem ordered_perm (F : FanModel P R) (edges : List (Fin n × Fin n)) :
    (ordered F edges).out.Perm (edges.map (encode F)) := Cost.sort_perm _ _ _

private theorem ordered_pairwise (F : FanModel P R) (edges : List (Fin n × Fin n)) :
    (ordered F edges).out.Pairwise (fun a b => a.projected.1 ≤ b.projected.1) := by
  have h := Cost.sort_pairwise slopeLE 4 (edges.map (encode F))
    (fun _ _ _ ha hb => decide_eq_true ((of_decide_eq_true ha).trans (of_decide_eq_true hb)))
    (fun a b => by simp [slopeLE,le_total])
  exact h.imp of_decide_eq_true

theorem row_eq (F : FanModel P R) (edges : List (Fin n × Fin n)) (p : Fin n) (j : Bool) :
    row F edges p j = (ordered F edges).out.filter (fun e => decide (e.key = key p j)) :=
  bucket_get _ _ _ (key_lt p j)

theorem row_mem (F : FanModel P R) (edges : List (Fin n × Fin n)) (p : Fin n) (j : Bool) (e : Entry n) :
    e ∈ row F edges p j ↔ e ∈ edges.map (encode F) ∧ e.edge.1 = p ∧ e.side = j := by
  rw [row_eq,List.mem_filter,(ordered_perm F edges).mem_iff,decide_eq_true_eq]
  exact and_congr_right (fun _ => key_eq)

theorem row_nodup (F : FanModel P R) (rep : Reports P R) (p : Fin n) (j : Bool) :
    (row F rep.edges p j).Nodup := by
  rw [row_eq]
  have hInjective : Function.Injective (encode F) := fun _ _ h => congrArg Entry.edge h
  exact ((ordered_perm F rep.edges).symm.nodup (rep.nodup.map hInjective)).filter _

private theorem report_vertex (F : FanModel P R) (rep : Reports P R) (p : Fin n) (j : Bool)
    {e : Entry n} (he : e ∈ row F rep.edges p j) :
    ∃ v : RightVertex P p, v.val = e.edge.2 ∧ v ∈ F.part p j ∧ e.projected = terrainPoint P p v := by
  obtain ⟨hm,hp,hJ⟩ := (row_mem F rep.edges p j e).mp he
  obtain ⟨edge,hEdge,rfl⟩ := List.mem_map.mp hm
  change edge.1 = p at hp
  let q : RightVertex P edge.1 := ⟨edge.2,rep.canonical edge hEdge⟩
  have hh : q ∈ F.part edge.1 (encode F edge).side := encode_part F rep hEdge
  subst p
  refine ⟨q,rfl,?_ ,rfl⟩
  simpa only [hJ] using hh

theorem row_complete (F : FanModel P R) (rep : Reports P R) (complete : rep.Complete)
    (p : Fin n) (j : Bool) {v : RightVertex P p} (hv : v ∈ F.part p j) :
    encode F (p,v.val) ∈ row F rep.edges p j := by
  have hEdge := complete v.property hv.1
  have hBand := encode_part F rep hEdge
  have hj : (encode F (p,v.val)).side = j :=
    ((F.angle p).wedge F.horizontal F.generalPosition).band_unique hBand.2 hv.2
  exact (row_mem F rep.edges p j _).mpr ⟨List.mem_map.mpr ⟨_,hEdge,rfl⟩,rfl,hj⟩

theorem row_targets_nodup (F : FanModel P R) (rep : Reports P R) (p : Fin n) (j : Bool) :
    ((row F rep.edges p j).map (fun e => e.edge.2)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply (row_nodup F rep p j).imp_of_mem
  intro a b ha hb hNe he
  obtain ⟨hA,hpa,_⟩ := (row_mem F rep.edges p j a).mp ha
  obtain ⟨hB,hpb,_⟩ := (row_mem F rep.edges p j b).mp hb
  obtain ⟨ea,_,rfl⟩ := List.mem_map.mp hA
  obtain ⟨eb,_,rfl⟩ := List.mem_map.mp hB
  have heq : ea = eb := Prod.ext (hpa.trans hpb.symm) he
  exact hNe (congrArg (encode F) heq)

theorem row_sorted (F : FanModel P R) (rep : Reports P R) (p : Fin n) (j : Bool) :
    (row F rep.edges p j).Pairwise (fun a b => a.projected.1 < b.projected.1) := by
  have hw : (row F rep.edges p j).Pairwise (fun a b => a.projected.1 ≤ b.projected.1) := by
    rw [row_eq]
    exact (ordered_pairwise F rep.edges).filter _
  have hd := List.pairwise_map.mp (row_targets_nodup F rep p j)
  apply (hw.and hd).imp_of_mem
  intro a b ha hb ⟨hle,hne⟩
  obtain ⟨u,hu,_,hA⟩ := report_vertex F rep p j ha
  obtain ⟨v,hv,_,hB⟩ := report_vertex F rep p j hb
  refine lt_of_le_of_ne hle (fun h => hne ?_)
  rw [hA,hB] at h
  have hUV := Projection.terrainSlope_injective F.generalPosition h
  exact hu.symm.trans ((congrArg Subtype.val hUV).trans hv)

theorem bucket_size (F : FanModel P R) (edges : List (Fin n × Fin n)) : (prepare F edges).out.size = 2*n := by
  simp [prepare,bucket,CutSchedule.scatter_size]

theorem total_row_length (F : FanModel P R) (edges : List (Fin n × Fin n)) :
    (∑ k : Fin (2*n), ((prepare F edges).out.getD k.val []).length) = edges.length := by
  let xs := (ordered F edges).out
  have hk (e : Entry n) (_ : e ∈ xs) : e.key < 2*n := key_lt e.edge.1 e.side
  have hPerm := (arrange_perm (2*n) Entry.key xs hk).length_eq
  rw [arrange_out,List.length_flatten,List.map_ofFn,List.sum_ofFn] at hPerm
  have hEq (k : Fin (2*n)) : (prepare F edges).out.getD k.val [] =
      xs.filter (fun e => decide (e.key = k.val)) := bucket_get _ _ _ k.isLt
  simp only [Function.comp_apply] at hPerm
  have hLen := (ordered_perm F edges).length_eq
  simp only [List.length_map] at hLen
  simpa only [hEq] using hPerm.trans hLen

theorem report_length (rep : Reports P R) : rep.edges.length ≤ n*n := by
  have h := rep.edges.toFinset.card_le_univ
  rwa [List.toFinset_card_of_nodup rep.nodup,Fintype.card_prod,Fintype.card_fin] at h

theorem prepare_steps (F : FanModel P R) (rep : Reports P R) :
    (prepare F rep.edges).steps ≤ 400*((rep.edges.length+1)*(n.log2+2))+8*n+12 := by
  let m := rep.edges.length
  let depth := 2*(n.log2+1)
  have hN : n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
  have hm : (rep.edges.map (encode F)).length ≤ 2^depth := by
    change (rep.edges.map (encode F)).length ≤ 2^(2*(n.log2+1))
    rw [List.length_map,Nat.mul_comm 2 (n.log2+1),Nat.pow_mul,Nat.pow_two]
    exact (report_length rep).trans (Nat.mul_le_mul hN hN)
  have hs := Cost.sort_steps_pow slopeLE 4 depth (rep.edges.map (encode F)) hm
  simp only [List.length_map,Nat.reduceAdd] at hs
  change (ordered F rep.edges).steps ≤ _ at hs
  have hFactor : 100*(depth+1) ≤ 200*(n.log2+2) := by omega
  have hMax : max 1 m ≤ m+1 := by omega
  have hLen : (ordered F rep.edges).out.length = m := by simpa only [List.length_map] using (ordered_perm F rep.edges).length_eq
  have hCheap : m+1 ≤ (m+1)*(n.log2+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hSort : (ordered F rep.edges).steps ≤ 200*((m+1)*(n.log2+2)) := by
    exact hs.trans ((Nat.mul_le_mul hFactor hMax).trans_eq (by ring))
  simp only [prepare,bucket,scatter_steps]
  change (ordered F rep.edges).steps+(12*(ordered F rep.edges).out.length+4+4*(2*n))+112*m+8 ≤
    400*((m+1)*(n.log2+2))+8*n+12
  rw [hLen]
  omega

theorem prepare_steps_of_covers_cycle (F : FanModel P R) (rep : Reports P R)
    (hCycle : n ≤ rep.edges.length) (hm : 0 < rep.edges.length) :
    (prepare F rep.edges).steps ≤ 840*(rep.edges.length*(n.log2+2)) := by
  have h := prepare_steps F rep
  have hBig := Nat.mul_le_mul_right (n.log2+2) (show rep.edges.length+1 ≤ 2*rep.edges.length by omega)
  rw [Nat.mul_assoc] at hBig
  have hLow : rep.edges.length ≤ rep.edges.length*(n.log2+2) := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem row_eq_source (F : FanModel P R) (rep : Reports P R) (p : Fin n) (j : Bool)
    {e : Entry n} (he : e ∈ row F rep.edges p j) : (p,e.edge.2) ∈ rep.edges := by
  obtain ⟨hm,hp,_⟩ := (row_mem F rep.edges p j e).mp he
  obtain ⟨original,hE,rfl⟩ := List.mem_map.mp hm
  change original.1 = p at hp
  rw [← hp]
  exact hE

def rankedPart (F : FanModel P R) (rep : Reports P R) (A : PreparedFans F rep)
    (complete : rep.Complete) (p : Fin n) (j : Bool) :
    RankedPart (F.part p j) := by
  let xs := A.row p j
  have hXs : xs = row F rep.edges p j := A.row_eq p j
  let records := xs.toArray
  let k := records.size
  let atRank (i : Fin k) := records[i.val]'i.isLt
  have member (i : Fin k) : atRank i ∈ row F rep.edges p j :=
    hXs ▸ (show atRank i ∈ xs from Array.getElem_mem_toList i.isLt)
  let label (i : Fin k) : RightVertex P p :=
    ⟨(atRank i).edge.2,rep.canonical (p,(atRank i).edge.2) (row_eq_source F rep p j (member i))⟩
  have point (i : Fin k) : (atRank i).projected = terrainPoint P p (label i) ∧ label i ∈ F.part p j := by
    obtain ⟨v,hv,hm,hPt⟩ := report_vertex F rep p j (member i)
    have hr : label i = v := Subtype.ext hv.symm
    exact ⟨hPt.trans (congrArg (terrainPoint P p) hr.symm),hr.symm ▸ hm⟩
  let read (i : Fin k) : {v : RightVertex P p // v ∈ F.part p j} := ⟨label i,(point i).2⟩
  have hLen : k = xs.length := List.size_toArray
  have hNo : (xs.map (fun e => e.edge.2)).Nodup := hXs.symm ▸ row_targets_nodup F rep p j
  have inj : Function.Injective read := by
    intro a b h
    have hEqual : (atRank a).edge.2 = (atRank b).edge.2 := congrArg (fun v => v.val.val) h
    have ha : a.val < (xs.map fun e => e.edge.2).length := by simpa [hLen] using a.isLt
    have hb : b.val < (xs.map fun e => e.edge.2).length := by simpa [hLen] using b.isLt
    apply Fin.ext
    apply hNo.eq_of_getElem_eq ha hb
    simpa only [atRank,records,List.getElem_map,List.getElem_toArray] using hEqual
  have surj : Function.Surjective read := by
    intro v
    have hMem : encode F (p,v.val.val) ∈ xs := hXs.symm ▸ row_complete F rep complete p j v.property
    obtain ⟨i,hi,hIndex⟩ := List.mem_iff_getElem.mp hMem
    let i' : Fin k := ⟨i,hLen.symm ▸ hi⟩
    refine ⟨i',Subtype.ext (Subtype.ext ?_)⟩
    change (records[i]'i'.isLt).edge.2 = v.val.val
    simp only [records,List.getElem_toArray,hIndex,encode]
  refine ⟨k,⟨fun i => (atRank i).projected,?_⟩,Equiv.ofBijective read ⟨inj,surj⟩,fun i => (point i).1⟩
  intro a b hab
  have ha : a.val < xs.length := hLen ▸ a.isLt
  have hb : b.val < xs.length := hLen ▸ b.isLt
  have hSorted : xs.Pairwise (fun a b => a.projected.1 < b.projected.1) := hXs.symm ▸ row_sorted F rep p j
  have hOrd := (List.pairwise_iff_getElem.mp hSorted) a.val b.val ha hb hab
  simpa only [atRank,records,List.getElem_toArray] using hOrd

theorem rankedPart_size (F : FanModel P R) (rep : Reports P R) (A : PreparedFans F rep)
    (complete : rep.Complete) (p : Fin n) (j : Bool) :
    (rankedPart F rep A complete p j).size = (A.row p j).length := List.size_toArray

theorem rankedPart_size_le (F : FanModel P R) (rep : Reports P R) (A : PreparedFans F rep)
    (complete : rep.Complete) (p : Fin n) (j : Bool) : (rankedPart F rep A complete p j).size ≤ n := by
  rw [rankedPart_size,A.row_eq]
  let labels := (row F rep.edges p j).map (fun e => e.edge.2)
  have hN : labels.Nodup := row_targets_nodup F rep p j
  have h := labels.toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup hN,Fintype.card_fin] at h
  simpa only [labels,List.length_map] using h

def rankedPartRun (F : FanModel P R) (rep : Reports P R) (A : PreparedFans F rep)
    (complete : rep.Complete) (p : Fin n) (j : Bool) :
    Counted (RankedPart (F.part p j)) :=
  let result := rankedPart F rep A complete p j
  ⟨result,16*result.size+4⟩

theorem rankedPartRun_steps (F : FanModel P R) (rep : Reports P R) (A : PreparedFans F rep)
    (complete : rep.Complete) (p : Fin n) (j : Bool) :
    (rankedPartRun F rep A complete p j).steps = 16*(A.row p j).length+4 := by
  simp only [rankedPartRun,rankedPart_size]

theorem rank_sizes_sum (F : FanModel P R) (rep : Reports P R) (A : PreparedFans F rep)
    (complete : rep.Complete) :
    (∑ e : Fin n × Bool, (rankedPart F rep A complete e.1 e.2).size) = rep.edges.length := by
  simp only [rankedPart_size,PreparedFans.row,A.correct]
  have h := Fintype.sum_equiv (keyEquiv n)
    (fun e : Fin n × Bool => ((prepare F rep.edges).out.getD (key e.1 e.2) []).length)
    (fun k : Fin (2*n) => ((prepare F rep.edges).out.getD k.val []).length)
    (fun _ => rfl)
  exact h.trans (total_row_length F rep.edges)

theorem rank_steps_sum (F : FanModel P R) (rep : Reports P R) (A : PreparedFans F rep)
    (complete : rep.Complete) :
    (∑ e : Fin n × Bool, (rankedPartRun F rep A complete e.1 e.2).steps) = 16*rep.edges.length+8*n := by
  simp only [rankedPartRun,Finset.sum_add_distrib,← Finset.mul_sum,rank_sizes_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  change 16*rep.edges.length+(n*2)*4 = 16*rep.edges.length+8*n
  ring

end FanPrepare
end
end ConvexLean.PolygonVisibility
