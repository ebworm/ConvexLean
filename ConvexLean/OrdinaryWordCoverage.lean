import ConvexLean.FastOrdinaryWords
import ConvexLean.FastPackedWords

/-! Integer start control and operand bounds for the short-word branch
    of the ordinary polygon algorithm. -/
namespace ConvexLean.OrdinaryWordCoverage

open Cost (Counted)
open StartWindows

variable {n : ℕ}

def doubleBits (threshold : ℕ) : ℕ → ℕ → ℕ → Counted ℕ
  | 0, _, bits => ⟨bits,4⟩
  | fuel+1, power, bits =>
    if threshold ≤ power then ⟨bits,8⟩
    else
      let rest := doubleBits threshold fuel (power+power) (bits+1)
      ⟨rest.out,rest.steps+12⟩

private theorem bits_minimal {n k : ℕ} (hk : 0 < k) (h : 2*n ≤ 2^k) :
    wordBits n ≤ k := by
  by_cases hn : n = 0
  · subst n
    simpa [wordBits] using Nat.succ_le_of_lt hk
  · have hPos : 2*n-1 ≠ 0 := by omega
    have hBelow : 2*n-1 < 2^k := by omega
    exact Nat.succ_le_of_lt ((Nat.log2_lt hPos).mpr hBelow)

theorem doubleBits_verified (n fuel k : ℕ) (hk : 0 < k) (hLo : k ≤ wordBits n)
    (hHi : wordBits n ≤ k+fuel) :
    (doubleBits (2*n) fuel (2^k) k).out = wordBits n ∧
      (doubleBits (2*n) fuel (2^k) k).steps ≤ 12*(wordBits n-k)+8 := by
  induction fuel generalizing k with
  | zero => simp [doubleBits]; omega
  | succ fuel ih =>
    by_cases ht : 2*n ≤ 2^k
    · have he := Nat.le_antisymm hLo (bits_minimal hk ht)
      simp [doubleBits,he,wordBits_bound]
    · have hLt : k < wordBits n := by
        by_contra! hle
        apply ht
        exact (wordBits_bound n).trans (Nat.pow_le_pow_right (by decide) hle)
      have h := ih (k+1) (by omega) hLt (by omega)
      have hPower : (2 : ℕ)^k+2^k = 2^(k+1) := by rw [Nat.pow_succ,Nat.mul_two]
      simp only [doubleBits,ite_eq_right ht,hPower]
      exact ⟨h.1,by omega⟩

def buildBits (n : ℕ) : Counted ℕ := doubleBits (2*n) (2*n+1) 2 1

theorem buildBits_verified (n : ℕ) :
    (buildBits n).out = wordBits n ∧ (buildBits n).steps ≤ 12*wordBits n+8 := by
  have hBound : wordBits n ≤ 1+(2*n+1) := by
    unfold wordBits
    have h := Nat.log2_le_self (2*n-1)
    omega
  have h := doubleBits_verified n (2*n+1) 1 (by decide) (wordBits_pos n) hBound
  exact ⟨h.1,h.2.trans (by omega)⟩

theorem wordBits_log (n : ℕ) : wordBits n ≤ n.log2+2 := by
  apply bits_minimal (by omega)
  have hn : n < 2 ^ (n.log2+1) := Nat.lt_log2_self
  rw [show n.log2+2 = (n.log2+1)+1 by omega,Nat.pow_succ]
  simpa only [Nat.mul_comm n 2] using Nat.mul_le_mul_right 2 hn.le

/-- A counted integer version of the same partition search as the ray
    rank search. The test decides whether to discard the lower half. -/
def search (lower : ℕ → Bool) : ℕ → ℕ → ℕ → Counted ℕ
  | 0, lo, _ => ⟨lo,4⟩
  | _+1, lo, 0 => ⟨lo,4⟩
  | fuel+1, lo, count+1 =>
    let half := (count+1)/2
    let rest :=
      if lower (lo+half) then search lower fuel (lo+half+1) (count-half)
      else search lower fuel lo half
    ⟨rest.out,rest.steps+20⟩

theorem search_reference (lower : ℕ → Bool) (read : ℕ → ℝ) (lam : ℝ)
    (hTest : ∀ i, lower i = true ↔ read i ≤ lam) (fuel lo count : ℕ) :
    (search lower fuel lo count).out = (RayRank.binary read lam fuel lo count).out ∧
      (search lower fuel lo count).steps ≤ 20*fuel+4 := by
  induction fuel generalizing lo count with
  | zero => simp [search,RayRank.binary]
  | succ fuel ih =>
    cases count with
    | zero => simp [search,RayRank.binary]
    | succ count =>
      let half := (count+1)/2
      by_cases h : read (lo+half) ≤ lam
      · have he := (hTest (lo+half)).mpr h
        have hr := ih (lo+half+1) (count-half)
        simp only [search,RayRank.binary,← show half = (count+1)/2 from rfl,ite_eq_left h,ite_eq_left he]
        exact ⟨hr.1,by omega⟩
      · have he : lower (lo+half) ≠ true := fun ht => h ((hTest _).mp ht)
        have hr := ih lo half
        simp only [search,RayRank.binary,← show half = (count+1)/2 from rfl,ite_eq_right h,ite_eq_right he]
        exact ⟨hr.1,by omega⟩

theorem load_le_iff {n U k : ℕ} (hU : 0 < U) :
    PaperRates.loadParameter n U ≤ k ↔ n ≤ k*U := by
  unfold PaperRates.loadParameter
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hU,Nat.succ_mul]
  omega

def buildLoad (n U b : ℕ) : Counted ℕ :=
  if U = 0 then ⟨0,4⟩
  else search (fun i => decide (i*U < n)) b 0 n

theorem buildLoad_verified (n U b : ℕ) (hb : n < 2^b) :
    (buildLoad n U b).out = PaperRates.loadParameter n U ∧
      (buildLoad n U b).steps ≤ 20*b+4 := by
  by_cases hU : U = 0
  · subst U
    simp [buildLoad,PaperRates.loadParameter]
  · have hPos := Nat.pos_of_ne_zero hU
    let read := fun i : ℕ => (i*U : ℕ)
    let lam : ℝ := (n : ℝ)-1
    have hTest (i : ℕ) : decide (i*U < n) = true ↔ (read i : ℝ) ≤ lam := by
      have ht : i*U < n ↔ i*U+1 ≤ n := by omega
      simp only [decide_eq_true_eq,ht,lam,le_sub_iff_add_le,read]
      exact_mod_cast (show i*U+1 ≤ n ↔ i*U+1 ≤ n from Iff.rfl)
    have h := search_reference (fun i => decide (i*U < n)) (fun i => (read i : ℝ)) lam hTest b 0 n
    have hn : PaperRates.loadParameter n U ≤ n := (load_le_iff hPos).mpr
      (by simpa using Nat.mul_le_mul_left n hPos)
    have he := RayRank.binary_out (fun i => (read i : ℝ)) lam b 0 n (PaperRates.loadParameter n U)
      hb (Nat.zero_le _) (by simpa using hn) (by
        intro i _ _
        rw [← hTest]
        simp only [decide_eq_true_eq,← not_le,(load_le_iff hPos)])
    simpa only [buildLoad,ite_eq_right hU,h.1,he,true_and] using h.2

theorem buildLoad_for_bits (n U : ℕ) :
    (buildLoad n U (buildBits n).out).out = PaperRates.loadParameter n U ∧
      (buildLoad n U (buildBits n).out).steps ≤ 20*wordBits n+4 := by
  rw [(buildBits_verified n).1]
  apply buildLoad_verified
  have h := wordBits_bound n
  have hPos : 0 < (2 : ℕ)^wordBits n := Nat.two_pow_pos _
  omega

noncomputable def chooseTargetsWords (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) (U : ℕ) : Counted (StartTargets n) :=
  let bits := buildBits n
  if directCase method n bits.out U then ⟨.initial (List.finRange n), bits.steps+16*n+48⟩
  else
    let load := buildLoad n U bits.out
    let d := load.out
    let fee := bits.steps+load.steps
    if hd : 0 < d then
      let rounds := stoppingScale method d U
      match rounds.out with
      | none => ⟨.initial (List.finRange n), fee+rounds.steps+16*n+64⟩
      | some last =>
        let result := selectBothRuns P select sorted d last hd
        ⟨.finite result.out,fee+rounds.steps+result.steps+64⟩
    else ⟨.initial (List.finRange n),fee+16*n+64⟩

theorem chooseTargetsWords_out (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) (U : ℕ) :
    (chooseTargetsWords P method select sorted U).out = (chooseTargets P method select sorted U).out := by
  have hBits := (buildBits_verified n).1
  have h := (buildLoad_for_bits n U).1
  rw [hBits] at h
  simp only [chooseTargetsWords,chooseTargets,hBits,h]
  by_cases hc : directCase method n (wordBits n) U
  · simp [hc]
  · simp only [ite_eq_right hc]
    by_cases hd : 0 < PaperRates.loadParameter n U
    · simp only [dite_eq_left hd]
      cases (stoppingScale method (PaperRates.loadParameter n U) U).out <;> rfl
    · simp [hd]

theorem chooseTargetsWords_steps (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) (U : ℕ) :
    (chooseTargetsWords P method select sorted U).steps ≤
      (chooseTargets P method select sorted U).steps+32*wordBits n+12 := by
  obtain ⟨hBits,hB⟩ := buildBits_verified n
  obtain ⟨hLoad,hL⟩ := buildLoad_for_bits n U
  rw [hBits] at hLoad hL
  simp only [chooseTargetsWords,chooseTargets,hBits,hLoad]
  by_cases hc : directCase method n (wordBits n) U
  · simp only [ite_eq_left hc]
    omega
  · simp only [ite_eq_right hc]
    by_cases hd : 0 < PaperRates.loadParameter n U
    · simp only [dite_eq_left hd]
      cases (stoppingScale method (PaperRates.loadParameter n U) U).out <;> dsimp only <;> omega
    · simp only [dite_eq_right hd]
      omega

noncomputable def startDriverWords (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) : Counted (ℕ × StartTargets n) :=
  let size := Estimate.estimate P
  let targets := chooseTargetsWords P method select sorted size.out
  ⟨(size.out,targets.out),size.steps+targets.steps+12⟩

theorem startDriverWords_out (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) :
    (startDriverWords P method select sorted).out = (startDriver P method select sorted).out := by
  simp [startDriverWords,startDriver,chooseTargetsWords_out]

theorem startDriverWords_steps (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) :
    (startDriverWords P method select sorted).steps ≤
      (startDriver P method select sorted).steps+32*wordBits n+12 := by
  have h := chooseTargetsWords_steps P method select sorted (Estimate.estimate P).out
  simp only [startDriverWords,startDriver]
  omega

/-- The logarithmic envelope covers signed geometric products, the control
    products, the step counter, and a spare sign and magnitude bit. -/
def envelope (n degree : ℕ) : ℕ :=
  FastOrdinary.comparisonBits n degree + 5*wordBits n + 128

theorem envelope_log (n degree : ℕ) :
    envelope n degree ≤ (131072*degree+262405)*(n.log2+2) := by
  let k := n.log2+2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have h := wordBits_log n
  have he : envelope n degree = (131072*degree+5)*wordBits n+262272 := by
    unfold envelope FastOrdinary.comparisonBits
    ring
  rw [he]
  change (131072*degree+5)*wordBits n+262272 ≤ (131072*degree+262405)*k
  calc
    _ ≤ (131072*degree+5)*k+262272 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ ≤ (131072*degree+5)*k+262400*k := Nat.add_le_add_left (by
      have := Nat.mul_le_mul_left 262400 hk
      omega) _
    _ = _ := by ring

private theorem product_power {a b i j : ℕ} (ha : a ≤ 2^i) (hb : b ≤ 2^j) :
    a*b ≤ 2^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

private theorem square_power {a i : ℕ} (h : a ≤ 2^i) : a^2 ≤ 2^(i*2) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left h 2

private theorem widen {a i j : ℕ} (h : a ≤ 2^i) (hij : i ≤ j) : a ≤ 2^j :=
  h.trans (Nat.pow_le_pow_right (by decide) hij)

private theorem signed_widen {a : ℤ} {i j : ℕ} (h : |a| ≤ 2^i) (hij : i < j) :
    |a| < 2^j :=
  h.trans_lt (pow_lt_pow_right₀ (by norm_num) hij)

theorem direct_operand_words (n U degree : ℕ) (hU : U ≤ n) :
    let b := wordBits n
    ∀ x ∈ [U^3,1024*n*b^2,U^2,1024*n*b,b,2*n,n+U-1,PaperRates.loadParameter n U],
      x < 2^envelope n degree := by
  let b := wordBits n
  have hn : n ≤ 2^b := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hb : b ≤ 2^b := Nat.le_of_lt Nat.lt_two_pow_self
  have hCap : U ≤ 2^b := hU.trans hn
  have h3 : U^3 ≤ 2^(b*3) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hCap 3
  have h2 := square_power hCap
  have hB := square_power hb
  have h1024 : (1024 : ℕ) ≤ 2^10 := by decide
  have h1024n := product_power h1024 hn
  have hRight := product_power h1024n hB
  have hRightPacked := product_power h1024n hb
  have hTop : n+U-1 ≤ 2^b := (by omega : n+U-1 ≤ 2*n).trans (wordBits_bound n)
  have hLoad : PaperRates.loadParameter n U ≤ n+U-1 := Nat.div_le_self _ _
  have hBounds (x : ℕ) (hx : x ≤ 2^(3*b+10)) : x < 2^envelope n degree :=
    hx.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold envelope; change 3*b+10 < _+5*b+128; omega))
  change ∀ x ∈ [U^3,1024*n*b^2,U^2,1024*n*b,b,2*n,n+U-1,PaperRates.loadParameter n U],
    x < 2^envelope n degree
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  apply hBounds
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact widen h3 (by omega)
  · exact widen hRight (by omega)
  · exact widen h2 (by omega)
  · exact widen hRightPacked (by omega)
  · exact widen hb (by omega)
  · exact widen (wordBits_bound n) (by omega)
  · exact widen hTop (by omega)
  · exact widen (hLoad.trans hTop) (by omega)

theorem indirect_operand_words (n U d degree : ℕ) {method : TestMethod} {last k : ℕ}
    (hU : U ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hAllow : allowedLength method d U (scale last)) (hk : k ≤ last+1) :
    ∀ x ∈ [scale k,8*scale k,64*d*(scale k)^2,U^2,scaleWidth d k,2*scaleWidth d k],
      x < 2^envelope n degree := by
  let b := wordBits n
  have hn : n ≤ 2^b := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hD : d ≤ 2^b := hdn.trans hn
  have hT0 := allowedLength_limit hd hAllow
  have hT1 : scale k ≤ n := by
    have h := scale_mono hk
    rw [scale_succ] at h
    omega
  have hT : scale k ≤ 2^b := hT1.trans hn
  have hEight : (8 : ℕ) ≤ 2^3 := by decide
  have hSixtyFour : (64 : ℕ) ≤ 2^6 := by decide
  have hTwice : (2 : ℕ) ≤ 2^1 := by decide
  have hProduct := product_power (product_power hSixtyFour hD) (square_power hT)
  have hWidth : scaleWidth d k ≤ 2^(6+b+b) := product_power (product_power hSixtyFour hD) hT
  have hBounds (x : ℕ) (hx : x ≤ 2^(3*b+10)) : x < 2^envelope n degree :=
    hx.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold envelope; change 3*b+10 < _+5*b+128; omega))
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  apply hBounds
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact widen hT (by omega)
  · exact widen (product_power hEight hT) (by omega)
  · exact widen hProduct (by omega)
  · exact widen (square_power (hU.trans hn)) (by omega)
  · exact widen hWidth (by omega)
  · exact widen (product_power hTwice hWidth) (by omega)

theorem actual_stop_words (n U degree : ℕ) {method : TestMethod}
    (hPos : 0 < U) (hU : U ≤ n) (hIndirect : ¬ directCase method n (wordBits n) U) :
    let d := PaperRates.loadParameter n U
    ∃ last, (stoppingScale method d U).out = some last ∧ ∀ k ≤ last+1,
      ∀ x ∈ [scale k,8*scale k,64*d*(scale k)^2,U^2,scaleWidth d k,2*scaleWidth d k],
        x < 2^envelope n degree := by
  let d := PaperRates.loadParameter n U
  have hn := hPos.trans_le hU
  have hdn := loadParameter_le hPos hn
  have hd : 0 < d := by
    have h := (PaperRates.loadParameter_bounds hPos hU).1
    change n ≤ d*U at h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.zero_mul] at h
    omega
  obtain ⟨_,last,hLast,hAllow,_,_⟩ := stoppingScale_verified (wordBits_pos n) hd hU hdn hIndirect
  exact ⟨last,hLast,fun k hk => indirect_operand_words n U d degree hU hd hdn hAllow hk⟩

theorem short_count_word (P : Input n) (degree : ℕ) :
    (FastOrdinary.run P .shortWords).steps < 2^envelope n degree :=
  (FastOrdinary.short_operation_counter P).trans_lt (Nat.pow_lt_pow_right (by decide)
    (by unfold envelope; omega))

/-- Arithmetic in each nonempty iteration of the load bisection. The two
    successor intervals maintain the initial bound `lo + count ≤ n`. -/
theorem loadCell_words (n U degree lo count : ℕ) (hU : U ≤ n) (hCell : lo+count+1 ≤ n) :
    let half := (count+1)/2
    let mid := lo+half
    mid+1+(count-half) ≤ n ∧ lo+half ≤ n ∧
      ∀ x ∈ [lo,count+1,half,mid,mid+1,count-half,mid*U,n],
        x < 2^envelope n degree := by
  let half := (count+1)/2
  let mid := lo+half
  have hHalf : half ≤ count := by dsimp [half]; omega
  have hLeft : lo+half ≤ n := by omega
  have hRight : mid+1+(count-half) ≤ n := by dsimp [mid]; omega
  let b := wordBits n
  have hN : n ≤ 2^b := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hSquare : mid*U ≤ 2^(b+b) := product_power (hLeft.trans hN) (hU.trans hN)
  have hWord : 2^(b+b) < (2 : ℕ)^envelope n degree :=
    Nat.pow_lt_pow_right (by decide) (by unfold envelope; omega)
  have hOrdinary (x : ℕ) (hx : x ≤ n) : x < 2^envelope n degree :=
    (widen (hx.trans hN) (by omega : b ≤ b+b)).trans_lt hWord
  refine ⟨hRight,hLeft,?_⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hOrdinary _ (by omega)
  · exact hOrdinary (count+1) (by omega)
  · exact hOrdinary half (by omega)
  · exact hOrdinary mid hLeft
  · exact hOrdinary (mid+1) (by omega)
  · exact hOrdinary (count-half) (by omega)
  · exact hSquare.trans_lt hWord
  · exact hOrdinary _ le_rfl

/-- Every multiplication or addition in a continuing doubling iteration
    stays inside the same logarithmic envelope as its comparison. -/
theorem bitCell_words (n degree fuel k : ℕ) (hFuel : fuel ≤ 2*n+1) (hk : k ≤ wordBits n)
    (hContinue : ¬ 2*n ≤ 2^k) :
    ∀ x ∈ [2*n,fuel,k,k+1,2^k,2^k+2^k], x < 2^envelope n degree := by
  let b := wordBits n
  have hThreshold : 2*n ≤ 2^b := wordBits_bound n
  have hK : k+1 ≤ b := by
    have hLt : 2^k < 2*n := by omega
    by_contra! he
    exact hContinue (hThreshold.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hPower : 2^k+2^k ≤ (2 : ℕ)^b := by
    rw [show (2 : ℕ)^k+2^k = 2^(k+1) by rw [Nat.pow_succ,Nat.mul_two]]
    exact Nat.pow_le_pow_right (by decide) hK
  have hFuel' : fuel ≤ 2^(b+1) := by
    have hp : 0 < (2 : ℕ)^b := Nat.two_pow_pos _
    rw [Nat.pow_succ,Nat.mul_two]
    omega
  have hWord (x : ℕ) (hx : x ≤ 2^(b+1)) : x < 2^envelope n degree :=
    hx.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold envelope; omega))
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hWord _ (widen hThreshold (by omega))
  · exact hWord _ hFuel'
  · exact hWord _ (widen (hk.trans Nat.lt_two_pow_self.le) (by omega))
  · exact hWord _ (widen (hK.trans Nat.lt_two_pow_self.le) (by omega))
  · exact hWord _ (widen (Nat.pow_le_pow_right (by decide) hk) (by omega))
  · exact hWord _ (widen hPower (by omega))

theorem score_word (P : Input n) (method : TestMethod) (degree : ℕ) :
    (FastOrdinary.run P method).out.length ≤ n ∧
      (FastOrdinary.run P method).out.length < 2^envelope n degree := by
  have h := (FastOrdinary.run_optimal P method).nodup
  have hLen : (FastOrdinary.run P method).out.length ≤ n := by
    rw [← List.toFinset_card_of_nodup h]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hPow : n ≤ 2^wordBits n := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  exact ⟨hLen,(hLen.trans hPow).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold envelope; omega))⟩

noncomputable section

open GeometricWordSize ShortWordBridge
open ChainReplacement (Edge Entry get)

def chooseShort (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ) :
    Counted (Option (List (Fin n))) :=
  let plan := startDriverWords P .shortWords select sorted
  let result := ShortStarts.testTargets P plan.out.1 plan.out.2
  ⟨result.out,plan.steps+result.steps+12⟩

theorem chooseShort_out (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ) :
    (chooseShort P select sorted).out = (ShortStarts.solve P select sorted).out := by
  simp [chooseShort,ShortStarts.solve,startDriverWords_out]

theorem chooseShort_steps (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ) :
    (chooseShort P select sorted).steps ≤ (ShortStarts.solve P select sorted).steps+32*wordBits n+12 := by
  have h := startDriverWords_steps P .shortWords select sorted
  simp only [chooseShort,ShortStarts.solve,startDriverWords_out]
  omega

def completeWithIntegerControls (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ) :
    Counted (List (Fin n)) :=
  let pre := OrdinaryPrecheck.run P
  match pre.out with
  | .solved vs => ⟨vs,pre.steps+4⟩
  | .hasTriangle _ =>
    let chosen := chooseShort P select sorted
    ⟨chosen.out.getD [],pre.steps+chosen.steps+4⟩

theorem completeWithIntegerControls_out (P : Input n) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) :
    (completeWithIntegerControls P select sorted).out = (ShortStarts.complete P select sorted).out := by
  unfold completeWithIntegerControls ShortStarts.complete
  cases he : (OrdinaryPrecheck.run P).out <;> simp [he,chooseShort_out]

theorem completeWithIntegerControls_steps (P : Input n) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) :
    (completeWithIntegerControls P select sorted).steps ≤
      (ShortStarts.complete P select sorted).steps+32*wordBits n+12 := by
  have h := chooseShort_steps P select sorted
  unfold completeWithIntegerControls ShortStarts.complete
  cases he : (OrdinaryPrecheck.run P).out <;> simp only [he] <;> omega

def actualRank (P : Input n) : PreparedRank P :=
  (RankInput.run (CoordinateCost.run P).out (FastOrdinary.prepared_x_injective P)).out

def actualTables (P : Input n) (tag : Bool) : Array ℝ :=
  (SlopeTable.run (inRun P tag)).out

def actualSelector (P : Input n) (tag : Bool) : WindowSelector n :=
  IntervalEndpoints.fastWindowSelector (inRun P tag) (actualTables P tag)

def solveRankedWithIntegerControls (P : Input n) : Counted (List (Fin n)) :=
  let up := SlopeTable.run (inRun P false)
  let down := SlopeTable.run (inRun P true)
  let sorted := fun tag : Bool => if tag then down.out else up.out
  let chosen := completeWithIntegerControls P (fun tag => IntervalEndpoints.fastWindowSelector (inRun P tag)
    (sorted tag)) sorted
  ⟨chosen.out,up.steps+down.steps+chosen.steps+20⟩

theorem solveRankedWithIntegerControls_out (P : Input n) :
    (solveRankedWithIntegerControls P).out = (FastOrdinary.solveRanked P .shortWords).out := by
  simp [solveRankedWithIntegerControls,FastOrdinary.solveRanked,FastOrdinary.testWithTables,
    completeWithIntegerControls_out]

theorem solveRankedWithIntegerControls_steps (P : Input n) :
    (solveRankedWithIntegerControls P).steps ≤ (FastOrdinary.solveRanked P .shortWords).steps+32*wordBits n+12 := by
  let up := SlopeTable.run (inRun P false)
  let down := SlopeTable.run (inRun P true)
  let slopes := fun tag : Bool => if tag then down.out else up.out
  let select := fun tag => IntervalEndpoints.fastWindowSelector (inRun P tag) (slopes tag)
  have h := completeWithIntegerControls_steps P select slopes
  change up.steps+down.steps+(completeWithIntegerControls P select slopes).steps+20 ≤
    up.steps+down.steps+(ShortStarts.complete P select slopes).steps+20+32*wordBits n+12
  omega

def runWithIntegerControls (P : Input n) : Counted (List (Fin n)) :=
  let coords := CoordinateCost.run P
  let ranked := RankInput.run coords.out (FastOrdinary.prepared_x_injective P)
  let polygon := solveRankedWithIntegerControls ranked.out.input
  ⟨polygon.out.map ranked.out.origin,coords.steps+ranked.steps+polygon.steps+6*polygon.out.length+16⟩

theorem runWithIntegerControls_out (P : Input n) :
    (runWithIntegerControls P).out = (FastOrdinary.run P .shortWords).out := by
  simp [runWithIntegerControls,FastOrdinary.run,solveRankedWithIntegerControls_out]

theorem runWithIntegerControls_steps (P : Input n) :
    (runWithIntegerControls P).steps ≤ (FastOrdinary.run P .shortWords).steps+32*wordBits n+12 := by
  let coords := CoordinateCost.run P
  let ranked := RankInput.run coords.out (FastOrdinary.prepared_x_injective P)
  have h := solveRankedWithIntegerControls_steps ranked.out.input
  simp only [runWithIntegerControls,FastOrdinary.run,solveRankedWithIntegerControls_out]
  change coords.steps+ranked.steps+(solveRankedWithIntegerControls ranked.out.input).steps+
      6*(FastOrdinary.solveRanked ranked.out.input .shortWords).out.length+16 ≤
    coords.steps+ranked.steps+(FastOrdinary.solveRanked ranked.out.input .shortWords).steps+
      6*(FastOrdinary.solveRanked ranked.out.input .shortWords).out.length+16+32*wordBits n+12
  omega

def actualPlan (P : Input n) : Counted (ℕ × StartTargets n) :=
  let R := actualRank P
  startDriverWords R.input .shortWords (actualSelector R.input) (actualTables R.input)

def trialTag : ShortStarts.Trial n → Bool
  | .initial _ => false
  | .finite m => m.tag

def trialMark : ShortStarts.Trial n → PackedCounts.Mark n
  | .initial p => ⟨p,none⟩
  | .finite m => ShortMark.finite m.mark

theorem actualTrials_global (P : Input n) : (actualPlan P).out.2.Global (actualRank P).input := by
  let R := actualRank P
  change (startDriverWords R.input .shortWords (actualSelector R.input) (actualTables R.input)).out.2.Global R.input
  rw [startDriverWords_out]
  apply startDriver_global
  intro tag
  have hX : Function.Injective (fun i => ((inRun R.input tag).pt i).1) := by
    simpa only [inRun_x] using R.input_x_injective
  simpa only [actualSelector,actualTables,SlopeTable.run_out] using
    fastWindowSelector_selectsGlobal (inRun R.input tag) hX

theorem actualTrial_count (P : Input n) :
    (ShortStarts.trials (actualPlan P).out.2).length ≤ 2*n^3 := by
  let R := actualRank P
  let select := actualSelector R.input
  let sorted := actualTables R.input
  let U := (Estimate.estimate R.input).out
  have hGlobal (tag : Bool) : SelectsGlobal (inRun R.input tag) (select tag) := by
    have hX : Function.Injective (fun i => ((inRun R.input tag).pt i).1) := by
      simpa only [inRun_x] using R.input_x_injective
    simpa only [select,actualSelector,actualTables,SlopeTable.run_out] using
      fastWindowSelector_selectsGlobal (inRun R.input tag) hX
  have hEach (d last : ℕ) (hd : 0 < d) (tag : Bool) :
      (selectStarts (inRun R.input tag) (select tag) (sorted tag) d last hd).out.length ≤ n^3 := by
    apply mark_list_length_le _ _ (selectStarts_nodup ..)
    intro mark hm
    exact selectStarts_global (hGlobal tag) _ _ _ hd hm
  have hInitial : (ShortStarts.trials (.initial (List.finRange n))).length ≤ 2*n^3 := by
    have hCube : n ≤ n^3 := by
      by_cases h : n = 0
      · simp [h]
      · simpa using Nat.pow_le_pow_right (by omega : 0 < n) (show 1 ≤ 3 by decide)
    simp only [ShortStarts.trials,List.length_map,List.length_finRange]
    omega
  change (ShortStarts.trials (startDriverWords R.input .shortWords select sorted).out.2).length ≤ _
  rw [startDriverWords_out]
  change (ShortStarts.trials (chooseTargets R.input .shortWords select sorted U).out).length ≤ _
  unfold chooseTargets
  split
  · exact hInitial
  · dsimp only
    split
    · rename_i hd
      split
      · exact hInitial
      · rename_i last _
        simp only [ShortStarts.trials,List.length_map,selectBothRuns_length]
        have h₁ := hEach (PaperRates.loadParameter n U) last hd false
        have h₂ := hEach (PaperRates.loadParameter n U) last hd true
        omega
    · exact hInitial

theorem actualTrial_index_word (P : Input n) (degree : ℕ) :
    (ShortStarts.trials (actualPlan P).out.2).length < 2^envelope n degree := by
  have hN : n ≤ 2^wordBits n := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hB : 2*n^3 ≤ 2^(1+wordBits n*3) :=
    product_power (by decide : (2 : ℕ) ≤ 2^1) (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hN _)
  exact ((actualTrial_count P).trans hB).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold envelope; omega))

theorem actualTrial_references (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (trial : ShortStarts.Trial n) (ht : trial ∈ ShortStarts.trials (actualPlan P).out.2) :
    ∃ cut : Cut n, CutSpells d (trialTag trial) cut (trialMark trial) := by
  have hGlobal := actualTrials_global P
  cases h : (actualPlan P).out.2 with
  | initial ps =>
    rw [h] at ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨none,rfl⟩
  | finite marks =>
    rw [h] at ht hGlobal
    obtain ⟨picked,hm,rfl⟩ := List.mem_map.mp ht
    obtain ⟨cut,hCut⟩ :=
      finite_cut_references P (actualRank P) d hd picked.tag picked.mark (hGlobal picked hm)
    exact ⟨some cut,hCut⟩

theorem actualTrial_frame_injective (P : Input n) (trial : ShortStarts.Trial n)
    (ht : trial ∈ ShortStarts.trials (actualPlan P).out.2) (upper : Bool) :
    Function.Injective (fun i => ((activeFrame (actualRank P) (trialTag trial) (trialMark trial) upper).pt i).1) := by
  let R := actualRank P
  have hvalid := ShortStarts.trials_valid_of_global R.input (actualPlan P).out.2 (actualTrials_global P) trial ht
  have hv : (trialMark trial).Valid (inRun R.input (trialTag trial)) := by
    cases trial
    · simp [trialMark,trialTag,PackedCounts.Mark.Valid]
    · exact hvalid
  have hX : Function.Injective (fun i => ((inRun R.input (trialTag trial)).pt i).1) := by
    simpa only [inRun_x] using R.input_x_injective
  have h := ShortMark.frame_x_injective _ _ hX hv
  cases upper <;> exact h

theorem actualTrial_last_and_events (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (trial : ShortStarts.Trial n) (ht : trial ∈ ShortStarts.trials (actualPlan P).out.2)
    (upper : Bool) (level : ℕ) :
    let R := actualRank P
    let Q := activeFrame R (trialTag trial) (trialMark trial) upper
    let layer := (FastChains.tables Q Finset.univ (trialMark trial).point ⊥ (level+1)).out.1
    ∃ cut : Cut n, CutSpells d (trialTag trial) cut (trialMark trial) ∧
      (∀ q entry, get layer q = some entry →
        ∃ u, entry.prev = some u ∧ entry.last =
          (signed upper ((Operand.markedSlope (trialTag trial) cut (originEdge R (u,q))).formula.value d) :
            ChainReplacement.Threshold)) ∧
      (∀ a : DynamicSweep.Activation n, a ∈ (DynamicSweep.prepare layer).out →
        ∃ u, a.time = signed upper
          ((Operand.markedSlope (trialTag trial) cut (originEdge R (u,a.vertex))).formula.value d)) ∧
      (∀ e : Edge n, ∀ m : MeetingTree.Meeting n, MeetingTree.meeting Q e = some m →
        m.pair = e ∧ m.time = signed upper
          ((Operand.markedSlope (trialTag trial) cut (originEdge R e)).formula.value d)) := by
  intro R Q layer
  obtain ⟨cut,hCut⟩ := actualTrial_references P d hd trial ht
  have hx := actualTrial_frame_injective P trial ht upper
  refine ⟨cut,hCut,?_,?_,?_⟩
  · intro q entry he
    exact actual_layer_last_word P R d hd (trialTag trial) upper (trialMark trial) cut hCut q level hx he
  · intro a ha
    obtain ⟨u,hu⟩ := activation_edge Q (trialMark trial).point level hx a ha
    exact ⟨u,hu.trans (marked_slope_reference P R d hd _ upper _ cut hCut _)⟩
  · intro e m hm
    obtain ⟨hPair,hTime⟩ := meeting_edge Q e m hm
    exact ⟨hPair,hTime.trans (marked_slope_reference P R d hd _ upper _ cut hCut _)⟩

theorem actualTrial_status (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (trial : ShortStarts.Trial n) (ht : trial ∈ ShortStarts.trials (actualPlan P).out.2) :
    let R := actualRank P
    ∃ cut : Cut n, CutSpells d (trialTag trial) cut (trialMark trial) ∧
      ∀ (upper after : Bool) (e : Edge n) (a b : Fin n),
        let Q := activeFrame R (trialTag trial) (trialMark trial) upper
        let time := Directions.edgeSlope Q e
        let check := statusCompare upper after d
          (.markedRay (trialTag trial) cut (originEdge R e) (R.origin a))
          (.markedRay (trialTag trial) cut (originEdge R e) (R.origin b))
          (.markedX (trialTag trial) cut (R.origin a)) (.markedX (trialTag trial) cut (R.origin b))
        check.steps ≤ 3538932 ∧
          (check.out = true ↔ if after then MeetingTree.After Q time a b else MeetingTree.Before Q time a b) := by
  intro R
  obtain ⟨cut,hCut⟩ := actualTrial_references P d hd trial ht
  refine ⟨cut,hCut,fun upper after e a b => ⟨statusCompare_steps ..,?_⟩⟩
  exact actual_status_word P R d hd (trialTag trial) upper after (trialMark trial) cut hCut e a b

theorem slope_table_references (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (tag : Bool)
    {i : ℕ} (hi : i < (actualTables (actualRank P).input tag).size) :
    ∃ e : Edge n, e.1 ≠ e.2 ∧ (actualTables (actualRank P).input tag)[i] =
      (Operand.markedSlope tag none (originEdge (actualRank P) e)).formula.value d := by
  let R := actualRank P
  let x := (actualTables R.input tag)[i]'hi
  have hx : x ∈ CrossingBound.pairSlopes (inRun R.input tag) := by
    have he : x ∈ (actualTables R.input tag).toList := by
      rw [List.mem_iff_getElem]
      exact ⟨i,by simpa using hi,by simp [x]⟩
    simpa [actualTables,SlopeTable.run_out,RayRank.sortedMarks] using he
  obtain ⟨e,he,hVal⟩ := Finset.mem_image.mp hx
  have hNe : e.1 ≠ e.2 := by simpa [CrossingBound.pairSlopes] using he
  have hValue := baseSlope_ranked P R d hd tag e
  exact ⟨e,hNe,hVal.symm.trans hValue.symm⟩

theorem interval_references (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (tag : Bool)
    (pool : List (RoundChoice n)) (q : IntervalEndpoints.Interval pool.length n)
    (hq : q ∈ (IntervalEndpoints.poolIntervals (inRun (actualRank P).input tag) pool).out) :
    ∃ e f : Edge n,
      q.low = (Operand.markedSlope tag none (originEdge (actualRank P) e)).formula.value d ∧
      q.high = (Operand.markedSlope tag none (originEdge (actualRank P) f)).formula.value d := by
  obtain ⟨_,e,f,_,_,_,he,hf⟩ := (IntervalEndpoints.poolIntervals_mem _ _ _).mp hq
  exact ⟨e,f,he.trans (baseSlope_ranked P _ d hd tag e).symm,
    hf.trans (baseSlope_ranked P _ d hd tag f).symm⟩

theorem next_gap_reference (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (incoming : Edge n) (cut : ℝ)
    (he : (firstGap (actualTables R.input tag) (Directions.edgeSlope (inRun R.input tag) incoming)).out =
      some cut) :
    ∃ next : Edge n, next.1 ≠ next.2 ∧
      cut = (midpointExpr tag (originEdge R incoming) (originEdge R next)).value d := by
  let Q := inRun R.input tag
  have he' := he
  rw [actualTables,SlopeTable.run_out] at he'
  obtain ⟨x,hx,_,hCut,_⟩ := firstGap_characterize (CrossingBound.pairSlopes Q) he'
  obtain ⟨e,hm,hx'⟩ := Finset.mem_image.mp hx
  have heNe : e.1 ≠ e.2 := by simpa [CrossingBound.pairSlopes] using hm
  refine ⟨e,heNe,?_⟩
  rw [midpointExpr_value,← slopeExpr_value,← slopeExpr_value]
  simp only [originEdge,baseSlope_ranked P R d hd tag]
  rw [← hx'] at hCut
  exact hCut

theorem initial_global (P : Input n) (tag : Bool) (width : ℕ) {mark : Mark n}
    (hm : mark ∈ (initialMarks (inRun P tag) (actualTables P tag) width).out) :
    mark ∈ globalMarks (inRun P tag) := by
  let Q := inRun P tag
  obtain ⟨e,hNe,_,hGap⟩ := initialMark_source Q (actualTables P tag) width hm
  rw [actualTables,SlopeTable.run_out] at hGap
  obtain ⟨next,hNext,hLt,hEq,hMin⟩ := firstGap_characterize (CrossingBound.pairSlopes Q) hGap
  apply (globalMarks_mem Q mark).mpr
  exact ⟨Directions.edgeSlope Q e,CrossingBound.edgeSlope_mem_pairSlopes hNe,next,
    hNext,hLt,fun a ha hBetween => hBetween.2.not_ge (hMin a ha hBetween.1),hEq⟩

theorem actualStage_global (P : Input n) (tag : Bool) (load k : ℕ) (hLoad : 0 < load) {mark : Mark n}
    (hm : mark ∈ stageInput (inRun (actualRank P).input tag) (actualSelector (actualRank P).input tag)
      load hLoad (initialMarks (inRun (actualRank P).input tag) (actualTables (actualRank P).input tag)
        (scaleWidth load 0)).out k) :
    mark ∈ globalMarks (inRun (actualRank P).input tag) := by
  let R := actualRank P
  let Q := inRun R.input tag
  cases k with
  | zero => exact initial_global R.input tag _ hm
  | succ k =>
    rw [stageInput_out] at hm
    have hX : Function.Injective (fun i => (Q.pt i).1) := by
      simpa only [Q,inRun_x] using R.input_x_injective
    have hGlobal : SelectsGlobal Q (actualSelector R.input tag) := by
      simpa only [actualSelector,actualTables,SlopeTable.run_out] using fastWindowSelector_selectsGlobal Q hX
    exact startPass_global hGlobal _ _ (scale_ge_four k) _ _ hm

theorem actualStage_reference (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (load k : ℕ) (hLoad : 0 < load) {mark : Mark n}
    (hm : mark ∈ stageInput (inRun (actualRank P).input tag) (actualSelector (actualRank P).input tag)
      load hLoad (initialMarks (inRun (actualRank P).input tag) (actualTables (actualRank P).input tag)
        (scaleWidth load 0)).out k) :
    ∃ cut : Endpoints n × Endpoints n, CutSpells d tag (some cut) (ShortMark.finite mark) :=
  finite_cut_references P (actualRank P) d hd tag mark (actualStage_global P tag load k hLoad hm)

theorem agenda_mark_reference (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag : Bool) (pool : List (RoundChoice n))
    (hChains : ∀ i : IntervalActive.Id pool.length, ∃ a b,
      ChainReplacement.Increasing (inRun R.input tag) a b pool[i.val].chosen.edges)
    {mark : Mark n}
    (hm : mark ∈ IntervalPass.marks (IntervalEndpoints.buildAgenda (actualTables R.input tag)
      (IntervalEndpoints.poolIntervals (inRun R.input tag) pool).out).out) :
    ∃ cut : Endpoints n × Endpoints n, CutSpells d tag (some cut) (ShortMark.finite mark) := by
  let Q := inRun R.input tag
  have hm' := hm
  rw [actualTables,SlopeTable.run_out] at hm'
  have hSlopes := (IntervalEndpoints.poolIntervals_wellFormed Q pool hChains).2
  have hGap := IntervalEndpoints.agenda_marks_valid (CrossingBound.pairSlopes Q) hSlopes hm'
  exact finite_cut_references P R d hd tag mark ((globalMarks_mem Q mark).mpr hGap)

theorem windowPoint_word (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (W : Slice n) (u : Fin W.count) :
    (basePoint tag (R.origin (W.embed u))).value d = ((W.input (inRun R.input tag)).pt u) := by
  rw [basePoint_ranked P R d hd tag,W.input_point]

theorem windowSlope_word (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (W : Slice n) (u v : Fin W.count) :
    (Operand.markedSlope tag none (R.origin (W.embed u), R.origin (W.embed v))).formula.value d =
      Directions.edgeSlope (W.input (inRun R.input tag)) (u,v) := by
  simp only [Operand.formula,marked,slopeExpr_value,windowPoint_word P R d hd tag W]
  rfl

theorem windowLayer_word (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (W : Slice n) (start q : Fin W.count) (threshold : ChainReplacement.Threshold)
    {level : ℕ} {entry : Entry W.count}
    (he : get (FastChains.tables (W.input (inRun R.input tag)) Finset.univ start threshold
      (level+1)).out.1 q = some entry) :
    ∃ u, entry.prev = some u ∧ entry.last =
      ((Operand.markedSlope tag none (R.origin (W.embed u), R.origin (W.embed q))).formula.value d :
        ChainReplacement.Threshold) := by
  let Q := W.input (inRun R.input tag)
  have hx' : Function.Injective (fun i => ((inRun R.input tag).pt i).1) := by
    simpa only [inRun_x] using R.input_x_injective
  have hx : Function.Injective (fun i => (Q.pt i).1) := W.input_x_injective _ hx'
  obtain ⟨u,hu⟩ := (FastChains.next_from_scores hx
    (FastChains.tables_score Q Finset.univ start threshold hx level)).2.1 q entry he
  obtain ⟨_,_,_,_,_,rfl⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hu
  refine ⟨u,rfl,?_⟩
  change ((Directions.edgeSlope Q (u,q) : ℝ) : ChainReplacement.Threshold) = _
  rw [windowSlope_word P R d hd tag W]

theorem projected_word (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (anchor i : Fin n) :
    (projected anchor i).value d = Projection.project ((sheared P).pt anchor) ((sheared P).pt i) := by
  rw [projected,projectExpr_value,fixedPoint_value d P hd,fixedPoint_value d P hd]

theorem projected_slope_word (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (anchor a b : Fin n) :
    (Operand.projectedSlope anchor (a,b)).formula.value d =
      slope (Projection.project ((sheared P).pt anchor) ((sheared P).pt a))
        (Projection.project ((sheared P).pt anchor) ((sheared P).pt b)) := by
  simp only [Operand.formula,slopeExpr_value,projected_word P d hd]

theorem projected_line_word (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (anchor a b i : Fin n) :
    (Operand.projectedRay anchor (a,b) i).formula.value d =
      RaySearch.intercept ((Operand.projectedSlope anchor (a,b)).formula.value d)
        (Projection.project ((sheared P).pt anchor) ((sheared P).pt i)) := by
  change (rayExpr (Operand.projectedSlope anchor (a,b)).formula (projected anchor i)).value d = _
  rw [rayExpr_value,projected_word P d hd]

def wordEdgeLE (d : Coordinates n) (tag : Bool) (a b : Endpoints n) : Counted Bool :=
  let xa := Operand.markedX tag none a.1
  let ya := Operand.markedX tag none a.2
  let xb := Operand.markedX tag none b.1
  let yb := Operand.markedX tag none b.2
  let ar := compareRun d xa ya
  let br := compareRun d xb yb
  let left := Operand.markedSlope tag none a
  let right := Operand.markedSlope tag none b
  let slopeLT := compareRun d left right
  let slopeGT := compareRun d right left
  let source := if ar.out then compareRun d xb xa else compareRun d xa xb
  ⟨(ar.out && !br.out) || (ar.out == br.out && (slopeLT.out || (!slopeGT.out && !source.out))),
    ar.steps+br.steps+slopeLT.steps+slopeGT.steps+source.steps+16⟩

theorem wordEdgeLE_steps (d : Coordinates n) (tag : Bool) (a b : Endpoints n) :
    (wordEdgeLE d tag a b).steps ≤ 5898216 := by
  let xa := Operand.markedX tag none a.1
  let ya := Operand.markedX tag none a.2
  let xb := Operand.markedX tag none b.1
  let yb := Operand.markedX tag none b.2
  let la := Operand.markedSlope tag none a
  let lb := Operand.markedSlope tag none b
  have ha := compareRun_steps d xa ya
  have hb := compareRun_steps d xb yb
  have h₁ := compareRun_steps d la lb
  have h₂ := compareRun_steps d lb la
  have h₃ := compareRun_steps d xa xb
  have h₄ := compareRun_steps d xb xa
  change (compareRun d xa ya).steps+(compareRun d xb yb).steps+(compareRun d la lb).steps+
    (compareRun d lb la).steps+
    (if (compareRun d xa ya).out then compareRun d xb xa else compareRun d xa xb).steps+16 ≤ _
  split <;> omega

private theorem compare_false_iff (d : Coordinates n) (a b : Operand n) :
    (compareRun d a b).out = false ↔ b.formula.value d ≤ a.formula.value d := by
  rw [← not_lt,← compareRun_spec]
  cases (compareRun d a b).out <;> decide

theorem wordEdgeLE_spec (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag : Bool) (a b : Edge n) :
    (wordEdgeLE d tag (originEdge R a) (originEdge R b)).out =
      Directions.edgeLEBool (inRun R.input tag) a b := by
  let Q := inRun R.input tag
  let X (u : Fin n) := Operand.markedX tag none (R.origin u)
  let S (e : Edge n) := Operand.markedSlope tag none (originEdge R e)
  let ar := (compareRun d (X a.1) (X a.2)).out
  let br := (compareRun d (X b.1) (X b.2)).out
  let ls := (compareRun d (S a) (S b)).out
  let gs := (compareRun d (S b) (S a)).out
  let src := (if ar then compareRun d (X b.1) (X a.1) else compareRun d (X a.1) (X b.1)).out
  have hX (u : Fin n) : (X u).formula.value d = (Q.pt u).1 := congrArg Prod.fst (basePoint_ranked P R d hd tag u)
  have hS (e : Edge n) : (S e).formula.value d = Directions.edgeSlope Q e :=
    baseSlope_ranked P R d hd tag e
  have hHalf (e : Edge n) : Directions.half Q e = if (compareRun d (X e.1) (X e.2)).out then 0 else 1 := by
    have ht := compareRun_spec d (X e.1) (X e.2)
    rw [hX,hX] at ht
    by_cases he : (Q.pt e.1).1 < (Q.pt e.2).1
    · simp [Directions.half,he,ht.mpr he]
    · simp [Directions.half,he,mt ht.mp he]
  have hSlopeLT : ls = true ↔ Directions.edgeSlope Q a < Directions.edgeSlope Q b := by
    simp only [ls,compareRun_spec,hS]
  have hSlopeGE : gs = false ↔ Directions.edgeSlope Q a ≤ Directions.edgeSlope Q b := by
    simp only [gs,compare_false_iff,hS]
  have hSrcLeft : (compareRun d (X a.1) (X b.1)).out = false ↔ (Q.pt b.1).1 ≤ (Q.pt a.1).1 := by
    simp only [compare_false_iff,hX]
  have hSrcRight : (compareRun d (X b.1) (X a.1)).out = false ↔ (Q.pt a.1).1 ≤ (Q.pt b.1).1 := by
    simp only [compare_false_iff,hX]
  have hHalfA : Directions.half Q a = if ar then 0 else 1 := hHalf a
  have hHalfB : Directions.half Q b = if br then 0 else 1 := hHalf b
  change ((ar && !br) || (ar == br && (ls || (!gs && !src)))) = Directions.edgeLEBool Q a b
  apply Bool.eq_iff_iff.mpr
  simp only [Directions.edgeLEBool,decide_eq_true_eq,← Directions.slope_lt_iff_cross,
    ← Directions.slope_eq_iff_cross,Directions.sourceOrder,hHalfA,hHalfB]
  change _ ↔ (if ar then (0 : ℕ) else 1) < (if br then 0 else 1) ∨
    (if ar then (0 : ℕ) else 1) = (if br then 0 else 1) ∧
      (Directions.edgeSlope Q a < Directions.edgeSlope Q b ∨
        Directions.edgeSlope Q a = Directions.edgeSlope Q b ∧
          (if (if ar then (0 : ℕ) else 1) = 0 then (Q.pt a.1).1 else -(Q.pt a.1).1) ≤
          (if (if br then (0 : ℕ) else 1) = 0 then (Q.pt b.1).1 else -(Q.pt b.1).1))
  cases ha : ar <;> cases hb : br <;>
    simp [src,ha,hSlopeLT,hSlopeGE,hSrcLeft,hSrcRight]
  all_goals
    constructor
    · rintro (hl | ⟨hle,hs⟩)
      · exact Or.inl hl
      · rcases lt_or_eq_of_le hle with hl | he
        · exact Or.inl hl
        · exact Or.inr ⟨he,hs⟩
    · rintro (hl | ⟨he,hs⟩)
      · exact Or.inl hl
      · exact Or.inr ⟨he.le,hs⟩

open WordArithmetic

def fractionFields (a : Fraction) : List ℤ := [a.num,a.den]

def addSubFields (a b : Fraction) : List ℤ :=
  [a.num*b.den,b.num*a.den,a.den*b.den]

def mulFields (a b : Fraction) : List ℤ := [a.num*b.num,a.den*b.den]

/-- All integer values exposed by evaluation, including the cross products
    formed before adding or subtracting, and the reciprocal fields used in division. -/
def registers {I : Type} (input : I → Fraction) : Expr I → List ℤ
  | .input i => fractionFields (input i)
  | .literal z => fractionFields (Fraction.ofInt z)
  | .add a b =>
    let x := a.eval input
    let y := b.eval input
    ((registers input a ++ registers input b) ++ addSubFields x y) ++ fractionFields (x.add y)
  | .sub a b =>
    let x := a.eval input
    let y := b.eval input
    ((registers input a ++ registers input b) ++ addSubFields x y) ++ fractionFields (x.sub y)
  | .mul a b =>
    let x := a.eval input
    let y := b.eval input
    (registers input a ++ registers input b) ++ mulFields x y
  | .div a b =>
    let x := a.eval input
    let y := (b.eval input).inv
    ((registers input a ++ registers input b) ++ fractionFields y) ++ mulFields x y

private theorem fraction_fields_fit {a : Fraction} {B : ℤ} (ha : a.Fits B) :
    ∀ z ∈ fractionFields a, |z| ≤ B := by
  intro z hz
  simp only [fractionFields,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact ha.1
  · simpa only [abs_of_pos a.den_pos] using ha.2

private theorem addSub_fields_fit {a b : Fraction} {B : ℤ} (ha : a.Fits B) (hb : b.Fits B) :
    ∀ z ∈ addSubFields a b, |z| ≤ 2*B^2 := by
  obtain ⟨h₁,h₂⟩ := Fraction.sideProducts_fit ha hb
  have h₃ : a.den*b.den ≤ B^2 := by
    rw [pow_two]
    exact mul_le_mul ha.2 hb.2 b.den_pos.le (a.den_pos.le.trans ha.2)
  have hp : 0 < a.den*b.den := mul_pos a.den_pos b.den_pos
  have hBound : B^2 ≤ 2*B^2 := by nlinarith [sq_nonneg B]
  intro z hz
  simp only [addSubFields,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact h₁.trans hBound
  · exact h₂.trans hBound
  · rw [abs_of_pos hp]; exact h₃.trans hBound

private theorem mul_fields_fit {a b : Fraction} {B : ℤ} (ha : a.Fits B) (hb : b.Fits B) :
    ∀ z ∈ mulFields a b, |z| ≤ 2*B^2 :=
  fraction_fields_fit (Fraction.fits_mul ha hb)

theorem registers_fit {I : Type} {B : ℤ} (hB : 1 ≤ B) (input : I → Fraction)
    (hInputs : ∀ x, (input x).Fits B) (e : Expr I) (hLit : e.LiteralsFit B) :
    ∀ z ∈ registers input e, |z| ≤ heightBound B e.depth := by
  have hCell (a b : Expr I) (hL : a.LiteralsFit B) (hR : b.LiteralsFit B) :
      let bound := heightBound B (max a.depth b.depth)
      (a.eval input).Fits bound ∧ (b.eval input).Fits bound :=
    ⟨(Expr.eval_fits hB input hInputs a hL).mono (heightBound_mono hB (le_max_left ..)),
      (Expr.eval_fits hB input hInputs b hR).mono (heightBound_mono hB (le_max_right ..))⟩
  induction e with
  | input i => exact fraction_fields_fit (hInputs i)
  | literal k => exact fraction_fields_fit (Fraction.fits_ofInt hB hLit)
  | add a b ihA ihB | sub a b ihA ihB | mul a b ihA ihB | div a b ihA ihB =>
    have hA := (hCell a b hLit.1 hLit.2).1
    have hR := (hCell a b hLit.1 hLit.2).2
    have hU := heightBound_mono hB (d := a.depth) (e := max a.depth b.depth+1) (by omega)
    have hV := heightBound_mono hB (d := b.depth) (e := max a.depth b.depth+1) (by omega)
    intro z hz
    simp only [registers,List.mem_append] at hz
    change |z| ≤ 2*(heightBound B (max a.depth b.depth))^2
    first
    | rcases hz with ((ha | hb) | hp) | hs
      · exact (ihA hLit.1 z ha).trans hU
      · exact (ihB hLit.2 z hb).trans hV
      · exact addSub_fields_fit hA hR z hp
      · exact fraction_fields_fit (Fraction.fits_add hA hR) z hs
    | rcases hz with ((ha | hb) | hp) | hs
      · exact (ihA hLit.1 z ha).trans hU
      · exact (ihB hLit.2 z hb).trans hV
      · exact addSub_fields_fit hA hR z hp
      · exact fraction_fields_fit (Fraction.fits_sub hA hR) z hs
    | rcases hz with (ha | hb) | hp
      · exact (ihA hLit.1 z ha).trans hU
      · exact (ihB hLit.2 z hb).trans hV
      · exact mul_fields_fit hA hR z hp
    | rcases hz with ((ha | hb) | hinv) | hp
      · exact (ihA hLit.1 z ha).trans hU
      · exact (ihB hLit.2 z hb).trans hV
      · have he := heightBound_mono hB (d := max a.depth b.depth) (e := max a.depth b.depth+1) (by omega)
        exact (fraction_fields_fit (Fraction.fits_inv hR) z hinv).trans he
      · exact mul_fields_fit hA (Fraction.fits_inv hR) z hp

theorem geometric_registers_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ)
    (hn : 0 < n) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree) :
    ∃ d : Coordinates n, d.Realizes P ∧ ∀ a b : Operand n,
      (∀ z ∈ registers d.fraction a.formula ++ registers d.fraction b.formula,
        |z| < (2 : ℤ)^envelope n degree) ∧
      let A := a.formula.eval d.fraction
      let B := b.formula.eval d.fraction
      |A.num*B.den| < (2 : ℤ)^envelope n degree ∧
      |B.num*A.den| < (2 : ℤ)^envelope n degree := by
  let m := wordBits n*degree+1
  let C : ℤ := (n : ℤ)^degree
  have hC : 1 ≤ C := one_le_pow₀ (by exact_mod_cast hn)
  obtain ⟨d,hd,hInputs⟩ := integer_sources P x y C hC hxy hx hy
  have hnB : n ≤ 2^wordBits n := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hnZ : (n : ℤ) ≤ 2^wordBits n := by exact_mod_cast hnB
  have hC' : C ≤ (2 : ℤ)^(wordBits n*degree) := by
    rw [pow_mul]
    change (n : ℤ)^degree ≤ ((2 : ℤ)^wordBits n)^degree
    exact pow_le_pow_left₀ (by exact_mod_cast (Nat.zero_le n)) hnZ degree
  have hInit : 2*C ≤ (2 : ℤ)^m := by
    calc
      _ ≤ 2*(2 : ℤ)^(wordBits n*degree) := mul_le_mul_of_nonneg_left hC' (by norm_num)
      _ = _ := by rw [show m = wordBits n*degree+1 from rfl,pow_succ,mul_comm]
  have hBig : 2 ≤ 2*C := by omega
  have hCap : heightBound (2*C) 16 ≤ (2 : ℤ)^((m+1)*2^16) := by
    rw [heightBound_closed]
    calc
      _ ≤ 2^(2^16-1) * ((2 : ℤ)^m)^(2^16) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) hInit _) (by positivity)
      _ = 2^(2^16-1 + m*2^16) := by rw [← pow_mul,← pow_add]
      _ ≤ _ := by apply pow_le_pow_right₀ (by norm_num); rw [Nat.add_mul,Nat.one_mul]; omega
  have hWidth : 2*((m+1)*2^16) < envelope n degree := by
    change FastOrdinary.comparisonBits n degree < _
    unfold envelope
    omega
  have hSmall : (m+1)*2^16 < envelope n degree := by omega
  refine ⟨d,hd,fun a b => ⟨?_,?_⟩⟩
  · intro z hz
    have hRead (c : Operand n) (hz' : z ∈ registers d.fraction c.formula) :
        |z| < (2 : ℤ)^envelope n degree :=
      signed_widen (((registers_fit (by omega) d.fraction hInputs c.formula (c.literalsFit hBig) z hz').trans
        (heightBound_mono (by omega) c.depth_le)).trans hCap) hSmall
    exact (List.mem_append.mp hz).elim (hRead a) (hRead b)
  · obtain ⟨hAB,hBA⟩ := Fraction.sideProducts_fit ((a.wordBound hBig hInputs).mono hCap)
      ((b.wordBound hBig hInputs).mono hCap)
    rw [← pow_mul,Nat.mul_comm _ 2] at hAB hBA
    exact ⟨signed_widen hAB hWidth,signed_widen hBA hWidth⟩

end

end ConvexLean.OrdinaryWordCoverage
