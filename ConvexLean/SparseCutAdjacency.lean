import ConvexLean.CutCoordinates
import ConvexLean.CutPortCodes
import Mathlib.Data.Nat.BinaryRec

/-! The highest differing bit selects the unique separating dyadic cut.
    A shared, linearly tabulated logarithm makes the query a fixed sequence
    of word operations and reads from the cached crossing arrays. -/
namespace ConvexLean.CutSchedule.SparseCutAdjacency

open Cost (Counted)
open DyadicCuts OrderedGraph

def logarithms : ℕ → Counted (Array ℕ)
  | 0 => ⟨#[],4⟩
  | k+1 =>
    let previous := logarithms k
    let value := if k < 2 then 0 else previous.out.getD (k >>> 1) 0 + 1
    ⟨previous.out.push value,previous.steps+12⟩

theorem logarithms_steps (K : ℕ) : (logarithms K).steps = 12*K+4 := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [logarithms,ih,Nat.mul_succ]

theorem logarithms_size (K : ℕ) : (logarithms K).out.size = K := by
  induction K with
  | zero => rfl
  | succ k ih => simp only [logarithms,Array.size_push,ih]

theorem logarithms_get {K x : ℕ} (hx : x < K) : (logarithms K).out.getD x 0 = x.log2 := by
  induction K generalizing x with
  | zero => omega
  | succ k ih =>
    have hSize := logarithms_size k
    let previous := (logarithms k).out
    have hPrev : previous.size = k := hSize
    have hValue : (if k < 2 then 0 else previous.getD (k >>> 1) 0 + 1) = k.log2 := by
      by_cases hSmall : k < 2
      · have h : k = 0 ∨ k = 1 := by omega
        rcases h with rfl | rfl <;> simp
      · have hHalf : (k >>> 1) < k := by
          rw [Nat.shiftRight_eq_div_pow]
          omega
        have hNonzero : (k >>> 1) ≠ 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          omega
        rw [ite_eq_right hSmall,show previous.getD (k >>> 1) 0 = (k >>> 1).log2 from ih hHalf,
          Nat.log2_eq_succ_log2_shiftRight hNonzero]
    change (previous.push _).getD x 0 = x.log2
    rw [hValue]
    by_cases hX : x < k
    · rw [← Array.getElem_eq_getD (h := by simpa [hPrev] using hx),Array.getElem_push,
        dite_eq_left (show x < previous.size by simpa [hPrev] using hX),
        Array.getElem_eq_getD]
      exact ih hX
    · have he : x = k := by omega
      subst x
      rw [← Array.getElem_eq_getD (h := by simp [hPrev]),Array.getElem_push,
        dite_eq_right (show ¬k < previous.size by simp [hPrev])]

private theorem xor_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have he := congrArg (fun x => a ^^^ x) h
    rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] at he
    exact he.symm
  · rintro rfl
    exact Nat.xor_self _

private theorem halves (a k : ℕ) : (a / 2^k) / 2 = a / 2^(k+1) := by
  rw [Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem xor_cut {n H : ℕ} (hPad : n ≤ 2^H) {a b : Fin n} (hab : a < b) :
    let k := (a.val ^^^ b.val).log2
    let j := a.val / 2^(k+1)
    ∃ hk : k < H, ∃ hj : j < 2^(H-(k+1)),
      a ∈ (cut (⟨⟨k,hk⟩,⟨j,hj⟩⟩ : CutIndex H)).left ∧
      b ∈ (cut (⟨⟨k,hk⟩,⟨j,hj⟩⟩ : CutIndex H)).right := by
  intro k j
  let d := a.val ^^^ b.val
  have hLess : a.val < b.val := hab
  have hNe : d ≠ 0 := fun h => hLess.ne (xor_zero_iff.mp h)
  have hD : d < 2^H := Nat.xor_lt_two_pow (a.isLt.trans_le hPad) (b.isLt.trans_le hPad)
  have hk : k < H := (Nat.log2_lt hNe).mpr hD
  have hTop : d < 2^(k+1) := Nat.lt_log2_self
  have hBot : 2^k ≤ d := (Nat.le_log2 hNe).mp le_rfl
  have hParent : a.val / 2^(k+1) = b.val / 2^(k+1) := by
    apply xor_zero_iff.mp
    rw [← Nat.xor_div_two_pow]
    exact Nat.div_eq_of_lt hTop
  have hDistinct : a.val / 2^k ≠ b.val / 2^k := by
    intro he
    have hz : d / 2^k = 0 := by
      change (a.val ^^^ b.val) / 2^k = 0
      rw [Nat.xor_div_two_pow,he,Nat.xor_self]
    have hP : 0 < (2 : ℕ)^k := Nat.pow_pos (by decide)
    have hLong := (Nat.le_div_iff_mul_le hP).mpr (by simpa using hBot : 1*2^k ≤ d)
    omega
  have hJ : j < 2^(H-(k+1)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.succ_le_of_lt hk)]
    exact a.isLt.trans_le hPad
  have hLeft := halves a.val k
  have hRight := (halves b.val k).trans hParent.symm
  change (a.val / 2^k)/2 = j at hLeft
  change (b.val / 2^k)/2 = j at hRight
  have hAB : a.val / 2^k ≤ b.val / 2^k := Nat.div_le_div_right hLess.le
  refine ⟨hk,hJ,?_,?_⟩
  · apply (left_iff _ _).mpr
    change a.val / 2^k = 2*j
    omega
  · apply (right_iff _ _).mpr
    change b.val / 2^k = 2*j+1
    omega

theorem base_shift {H : ℕ} (i : CutIndex H) :
    base i = i.2.val <<< (i.1.val+1) := by
  simp only [base,side,Nat.shiftLeft_eq,Nat.pow_succ]
  ac_rfl

theorem side_shift {H : ℕ} (i : CutIndex H) : side i = 1 <<< i.1.val := by
  simp [side,Nat.shiftLeft_eq]

def readEdge (A : Arrays) (size x y : ℕ) : Bool :=
  match A.f x, A.g y with
  | some f, some g => decide (f < size ∧ g < size ∧ f ≤ y ∧ x ≤ g)
  | _, _ => false

private def testAt {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (a b : Fin n) (k j : ℕ) : Bool :=
  if hk : k < H then
    if hj : j < 1 <<< (H-(k+1)) then
      let i : CutIndex H := ⟨⟨k,hk⟩,⟨j, by simpa [Nat.shiftLeft_eq] using hj⟩⟩
      let size := 1 <<< k
      let first := j <<< (k+1)
      let x := a.val - first
      let y := b.val - (first+size)
      readEdge (F.arrays i) size x y
    else false
  else false

def test {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (logs : Array ℕ) (a b : Fin n) : Bool :=
  if a < b then
    let k := logs.getD (a.val ^^^ b.val) 0
    testAt F a b k (a.val >>> (k+1))
  else false

def testMeasured {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (logs : Array ℕ) (a b : Fin n) : Counted Bool := ⟨test F logs a b,42⟩

theorem testMeasured_steps {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (logs : Array ℕ) (a b : Fin n) : (testMeasured F logs a b).steps = 42 := rfl

private theorem lookup_correct {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hX : G.Capped) {i : CutIndex H} {a b : Fin n}
    (ha : a ∈ (cut i).left) (hb : b ∈ (cut i).right) :
    readEdge (F.arrays i) (side i) (a.val - base i) (b.val - (base i+side i)) = true ↔ G.edge a b := by
  let x := a.val - base i
  let y := b.val - (base i+side i)
  let A := F.arrays i
  have ha' := Finset.mem_Ico.mp ((padded_left_iff i a).mpr ha)
  have hb' := Finset.mem_Ico.mp ((padded_right_iff i b).mpr hb)
  have hx : x < A.side := by
    change a.val-base i < (F.arrays i).side
    rw [F.side_eq]
    omega
  have hy : y < A.side := by
    change b.val-(base i+side i) < (F.arrays i).side
    rw [F.side_eq]
    omega
  have hxE : base i+x = a.val := Nat.add_sub_of_le ha'.1
  have hyE : base i+A.side+y = b.val := by
    change base i+(F.arrays i).side+(b.val-(base i+side i)) = b.val
    rw [F.side_eq,Nat.add_sub_of_le hb'.1]
  have hEdge : G.edge a b ↔ G.padNat.edge (base i+x) (base i+A.side+y) := by
    rw [hxE,hyE,padNat_edge]
  rw [hEdge]
  change readEdge A (side i) x y = true ↔ _
  have hSide : side i = A.side := (F.side_eq i).symm
  rw [hSide]
  unfold readEdge
  cases hF : A.f x with
  | none =>
    simp only [Bool.false_eq_true,false_iff]
    intro h
    obtain ⟨_,_,he,_⟩ := Offset.first_compiles (F.models i) hx hy h
    rw [hF] at he
    contradiction
  | some f =>
    cases hG : A.g y with
    | none =>
      simp only [Bool.false_eq_true,false_iff]
      intro h
      obtain ⟨_,_,he,_⟩ := Offset.last_compiles (F.models i) hx hy h
      rw [hG] at he
      contradiction
    | some g =>
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hf,hg,hx',hy'⟩
        exact (Offset.edge_iff (F.models i) (padNat_capped hX) hx hy hf hg hF hG).mpr ⟨hx',hy'⟩
      · intro h
        obtain ⟨f',hf,hfEq,hLe⟩ := Offset.first_compiles (F.models i) hx hy h
        obtain ⟨g',hg,hgEq,hGe⟩ := Offset.last_compiles (F.models i) hx hy h
        have hef : f = f' := Option.some.inj (hF.symm.trans hfEq)
        have heg : g = g' := Option.some.inj (hG.symm.trans hgEq)
        subst f' g'
        exact ⟨hf,hg,hLe,hGe⟩

theorem test_iff {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped) (a b : Fin n) :
    test F (logarithms (2^H)).out a b = true ↔ G.edge a b := by
  by_cases hab : a < b
  · let k := (a.val ^^^ b.val).log2
    let j := a.val / 2^(k+1)
    obtain ⟨hk,hj,ha,hb⟩ := xor_cut hPad hab
    change k < H at hk
    change j < 2^(H-(k+1)) at hj
    let i : CutIndex H := ⟨⟨k,hk⟩,⟨j,hj⟩⟩
    have ha' : a ∈ (cut i).left := ha
    have hb' : b ∈ (cut i).right := hb
    have hLog : (logarithms (2^H)).out.getD (a.val ^^^ b.val) 0 = k :=
      logarithms_get (Nat.xor_lt_two_pow (a.isLt.trans_le hPad) (b.isLt.trans_le hPad))
    have hJ : a.val >>> (k+1) = j := Nat.shiftRight_eq_div_pow _ _
    have hJ' : j < 1 <<< (H-(k+1)) := by simpa [Nat.shiftLeft_eq] using hj
    rw [test,ite_eq_left hab]
    change testAt F a b ((logarithms (2^H)).out.getD (a.val ^^^ b.val) 0)
      (a.val >>> ((logarithms (2^H)).out.getD (a.val ^^^ b.val) 0+1)) = true ↔ G.edge a b
    rw [hLog,hJ]
    unfold testAt
    rw [dite_eq_left hk,dite_eq_left hJ']
    change readEdge (F.arrays i) (1 <<< k) (a.val - (j <<< (k+1)))
      (b.val - ((j <<< (k+1)) + (1 <<< k))) = true ↔ G.edge a b
    have hBase : j <<< (k+1) = base i := (base_shift i).symm
    have hSize : 1 <<< k = side i := (side_shift i).symm
    rw [hBase,hSize]
    exact lookup_correct F hX ha' hb'
  · rw [test,ite_eq_right hab]
    exact ⟨fun h => by contradiction,fun he => (hab (G.edge_lt he)).elim⟩

def prepare {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) :
    Counted (Fin n → Fin n → Bool) :=
  let logs := logarithms (2^H)
  ⟨test F logs.out,logs.steps⟩

theorem prepare_verified {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped) : ∀ a b, (prepare F).out a b = true ↔ G.edge a b :=
  test_iff F hPad hX

theorem prepare_steps {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) :
    (prepare F).steps = 12*2^H+4 := logarithms_steps _

end ConvexLean.CutSchedule.SparseCutAdjacency
