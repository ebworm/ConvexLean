import ConvexLean.CutHierarchy
import ConvexLean.CutPortCodes

/-! Read a certified cut from the built hierarchy by its existing
    dyadic level and horizontal index. -/
namespace ConvexLean.CutSchedule.Hierarchy

open Cost (Counted)
open OrderedGraph DyadicCuts

theorem build_certified_local {G : OrderedGraph ℕ} (hX : G.Capped) (read : ℕ → ℕ → Arrays)
    (base H : ℕ)
    (hCross : ∀ b h, base ≤ b → b + 2^(h+1) ≤ base + 2^H → Inside.Crossing G b (normalize read b h)) :
    Inside.Models G base (2^H) (build read base H).out.inner ∧
      Certified G base H (build read base H).out.cuts := by
  induction H generalizing base with
  | zero => exact ⟨Inside.singleton_models G base,.singleton base⟩
  | succ h ih =>
    let L := (build read base h).out
    let R := (build read (base+2^h) h).out
    let inside := Inside.install (normalize read base h) L.inner R.inner
    let A := (Extremes.install inside).out
    have hPow : (2 : ℕ)^(h+1) = 2^h+2^h := by rw [Nat.pow_succ,Nat.mul_two]
    have hCL b d (hl : base ≤ b) (hr : b + 2^(d+1) ≤ base+2^h) :=
      hCross b d hl (hr.trans (Nat.add_le_add_left (by rw [hPow]; exact Nat.le_add_right ..) _))
    have hCR b d (hl : base+2^h ≤ b) (hr : b + 2^(d+1) ≤ base+2^h+2^h) :=
      hCross b d ((Nat.le_add_right ..).trans hl) (by simpa only [hPow,Nat.add_assoc] using hr)
    obtain ⟨hL,hLT⟩ := ih base hCL
    obtain ⟨hR,hRT⟩ := ih (base+2^h) hCR
    have hC := hCross base h le_rfl le_rfl
    have hM : Offset.Models G base A := Extremes.install_models (Inside.install_known hC hL hR)
    have hAX : Inside.Crossing G base A := ⟨hC.first,hC.last,hC.first_bound,hC.last_bound⟩
    have hJoin := Inside.join_models hX hAX hM hL hR
    change Inside.Models G base (2^(h+1)) (Inside.join A L.inner R.inner).out ∧
      Certified G base (h+1) (.fork A L.cuts R.cuts)
    rw [hPow]
    exact ⟨hJoin,.fork rfl hM hLT hRT⟩

def lookup : (height : ℕ) → Prepared → (depth index : ℕ) → Counted (Option Arrays)
  | 0, _, _, _ => ⟨none,4⟩
  | _+1, .singleton, _, _ => ⟨none,4⟩
  | h+1, .fork A L R, depth, index =>
    if depth = h then ⟨some A,4⟩
    else
      let half := 2 ^ (h-(depth+1))
      let recurse := if index < half then lookup h L depth index else lookup h R depth (index-half)
      ⟨recurse.out,recurse.steps+16⟩

theorem lookup_steps (T : Prepared) (height depth index : ℕ) :
    (lookup height T depth index).steps ≤ 16*height+4 := by
  induction height generalizing T index with
  | zero => rfl
  | succ h ih =>
    cases T with
    | singleton => simp [lookup]
    | fork A L R =>
      by_cases he : depth = h
      · simp [lookup,he]
      · by_cases hi : index < 2^(h-(depth+1))
        · simp only [lookup,ite_eq_right he,ite_eq_left hi]
          have hh := ih L index
          omega
        · simp only [lookup,ite_eq_right he,ite_eq_right hi]
          have hh := ih R (index-2^(h-(depth+1)))
          omega

theorem Certified.lookup {G : OrderedGraph ℕ} {origin H : ℕ} {T : Prepared}
    (hT : Certified G origin H T) {depth index : ℕ} (hd : depth < H)
    (hi : index < 2^(H-(depth+1))) :
    ∃ A, (Hierarchy.lookup H T depth index).out = some A ∧ A.side = 2^depth ∧
      Offset.Models G (origin+(2*index)*2^depth) A := by
  induction hT generalizing depth index with
  | singleton => omega
  | @fork origin h D L R hs hM hL hR ihL ihR =>
    by_cases he : depth = h
    · subst depth
      have hI : index = 0 := by
        have : index < 1 := by simpa using hi
        omega
      subst index
      exact ⟨D,by simp [Hierarchy.lookup],hs,by simpa using hM⟩
    · have hd' : depth < h := by omega
      let half := 2^(h-(depth+1))
      have hExp : h+1-(depth+1) = h-(depth+1)+1 := by omega
      have hi' : index < half+half := by
        simpa only [hExp,Nat.pow_succ,Nat.mul_two] using hi
      by_cases hIndex : index < half
      · obtain ⟨A,hA,hS,hModel⟩ := ihL hd' hIndex
        exact ⟨A,by simpa [Hierarchy.lookup,he,half,hIndex] using hA,hS,hModel⟩
      · have hRest : index-half < half := by omega
        obtain ⟨A,hA,hS,hModel⟩ := ihR hd' hRest
        have hPow : (2 : ℕ)^h = 2*half*2^depth := by
          calc
            (2 : ℕ)^h = 2^((h-(depth+1))+1+depth) := congrArg (2^·) (by omega)
            _ = 2*half*2^depth := by
              rw [Nat.pow_add,Nat.pow_succ]
              unfold half
              ring
        have hId : half + (index-half) = index := by omega
        have hBase : origin+2^h+(2*(index-half))*2^depth = origin+(2*index)*2^depth := by
          rw [hPow]
          calc
            origin+2*half*2^depth+(2*(index-half))*2^depth =
                origin+(2*(half+(index-half)))*2^depth := by ring
            _ = origin+(2*index)*2^depth := by rw [hId]
        rw [hBase] at hModel
        exact ⟨A,by simpa [Hierarchy.lookup,he,half,hIndex] using hA,hS,hModel⟩

def emptyArrays (s : ℕ) : Arrays := ⟨s,#[],#[],#[],#[],#[],#[]⟩

def CutFamily.ofCertified {n H : ℕ} {G : OrderedGraph (Fin n)} {T : Prepared}
    (hT : Certified G.padNat 0 H T) : DyadicCuts.CutFamily G H where
  arrays i := ((lookup H T i.1.val i.2.val).out).getD (emptyArrays (side i))
  side_eq i := by
    obtain ⟨A,hA,hS,_⟩ := hT.lookup i.1.isLt i.2.isLt
    simp [hA,hS,side]
  models i := by
    obtain ⟨A,hA,_,hM⟩ := hT.lookup i.1.isLt i.2.isLt
    simpa [hA,DyadicCuts.base,side] using hM

def buildFamily {n H : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped)
    (read : ℕ → ℕ → Arrays)
    (hC : ∀ b h, b+2^(h+1) ≤ 2^H → Inside.Crossing G.padNat b (normalize read b h)) :
    DyadicCuts.CutFamily G H :=
  CutFamily.ofCertified (build_certified_local (padNat_capped hX) read 0 H
    (fun b h _ hB => hC b h (by simpa using hB))).2

/-- Charge each call to the supplied crossing-array routine once, at the
    cut that uses it. -/
def buildMeasured (read : ℕ → ℕ → Counted Arrays) (base : ℕ) : ℕ → Counted Result
  | 0 => ⟨⟨Inside.singleton,.singleton⟩,4⟩
  | h+1 =>
    let L := buildMeasured read base h
    let R := buildMeasured read (base+2^h) h
    let cross := read base h
    let input := {cross.out with side := 2^h}
    let inside := Inside.install input L.out.inner R.out.inner
    let cut := Extremes.install inside
    let merged := Inside.join cut.out L.out.inner R.out.inner
    ⟨⟨merged.out,.fork cut.out L.out.cuts R.out.cuts⟩,
      L.steps + R.steps + cut.steps + merged.steps + 16 + cross.steps⟩

def crossingSteps (read : ℕ → ℕ → Counted Arrays) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => crossingSteps read base h + crossingSteps read (base+2^h) h + (read base h).steps

theorem buildMeasured_out (read : ℕ → ℕ → Counted Arrays) (base H : ℕ) :
    (buildMeasured read base H).out = (build (fun b h => (read b h).out) base H).out := by
  induction H generalizing base with
  | zero => rfl
  | succ h ih => simp only [buildMeasured,build,normalize,ih]

theorem buildMeasured_steps (read : ℕ → ℕ → Counted Arrays) (base H : ℕ) :
    (buildMeasured read base H).steps =
      (build (fun b h => (read b h).out) base H).steps + crossingSteps read base H := by
  induction H generalizing base with
  | zero => rfl
  | succ h ih =>
    simp only [buildMeasured,build,normalize,ih,crossingSteps,buildMeasured_out]
    omega

theorem buildMeasured_bound (read : ℕ → ℕ → Counted Arrays) (base H : ℕ) :
    (buildMeasured read base H).steps ≤
      256*(2^H)*(H+1) + crossingSteps read base H := by
  rw [buildMeasured_steps]
  exact Nat.add_le_add_right (build_steps _ _ _) _

end ConvexLean.CutSchedule.Hierarchy
