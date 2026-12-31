import ConvexLean.CutOffset
import Mathlib.Data.List.MinMax
import Init.Data.List.Scan.Lemmas

/-! Stable buckets and a prefix minimum scan compute the two qualifying
    extrema of a cut from its first- and last-neighbor arrays. -/
namespace ConvexLean.CutSchedule.Extremes

open Cost (Counted)

def bucketHeads (s : ℕ) (B : Array (List ℕ)) : List ℕ :=
  List.ofFn fun i : Fin s => ((B.getD i.val []).head?).getD s

def decode (s x : ℕ) : Option ℕ := if x < s then some x else none

def prefixTable (s : ℕ) (endpoint : ℕ → Option ℕ) : Counted (Array (Option ℕ)) :=
  let B := bucket s (fun x => (endpoint x).getD s) (List.range s)
  let values := (bucketHeads s B.out).scanl min s
  ⟨(values.tail.map (decode s)).toArray, B.steps + 28 * s + 8⟩

theorem prefixTable_steps (s : ℕ) (endpoint : ℕ → Option ℕ) :
    (prefixTable s endpoint).steps = 44*s + 12 := by
  simp only [prefixTable,bucket,scatter_steps,List.length_range]
  omega

private theorem foldl_min_characterize (s : ℕ) (xs : List ℕ) (x : ℕ) (hx : x < s) :
    xs.foldl min s = x ↔ x ∈ xs ∧ ∀ z ∈ xs, x ≤ z := by
  rw [List.foldl_min]
  cases h : xs.min? with
  | none =>
    have he : xs = [] := by
      by_contra hn
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_iff.mpr hn)
      simp [h] at ha
    subst xs
    simp [hx.ne']
  | some m =>
    have hm := (List.min?_eq_some_iff.mp h).1
    constructor
    · intro he
      change min s m = x at he
      have hsm : m < s := by
        by_contra! hn
        rw [min_eq_left hn] at he
        exact hx.ne' he
      have hEq : m = x := by rwa [min_eq_right hsm.le] at he
      subst m
      exact List.min?_eq_some_iff.mp h
    · rintro ⟨hi,hu⟩
      have hEq : m = x := le_antisymm ((List.min?_eq_some_iff.mp h).2 x hi) (hu m hm)
      simp [hEq,min_eq_right hx.le]

private theorem scanned_value {s y : ℕ} {endpoint : ℕ → Option ℕ} (hy : y < s) :
    (prefixTable s endpoint).out.getD y none =
      decode s (((bucketHeads s (bucket s (fun x => (endpoint x).getD s) (List.range s)).out).take (y+1)).foldl min s) := by
  let xs := bucketHeads s (bucket s (fun x => (endpoint x).getD s) (List.range s)).out
  let scanned := xs.scanl min s
  have hLen : xs.length = s := by simp [xs,bucketHeads]
  have hV : (scanned.tail.map (decode s))[y]? =
      some (decode s ((xs.take (y+1)).foldl min s)) := by
    rw [List.getElem?_map, List.getElem?_tail, List.getElem?_scanl, ite_eq_left (by omega : y+1 ≤ xs.length)]
    rfl
  change ((scanned.tail.map (decode s)).toArray).getD y none = _
  rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray,hV]
  rfl

private theorem heads_at {s t : ℕ} {endpoint : ℕ → Option ℕ} {x : ℕ} (ht : t < s) (hx : x < s) :
    (bucketHeads s (bucket s (fun x => (endpoint x).getD s) (List.range s)).out)[t]? = some x ↔
      endpoint x = some t ∧ ∀ z < s, endpoint z = some t → x ≤ z := by
  let keys := (List.range s).filter (fun z => decide ((endpoint z).getD s = t))
  have hKey (z : ℕ) : z ∈ keys ↔ z < s ∧ endpoint z = some t := by
    simp only [keys,List.mem_filter,List.mem_range,decide_eq_true_eq]
    cases h : endpoint z <;> simp [ht.ne']
  have hSort : keys.Pairwise (fun a b => min a b = a) :=
    (List.pairwise_lt_range.filter _).imp (fun h => min_eq_left h.le)
  rw [bucketHeads, List.getElem?_ofFn, dite_eq_left ht, bucket_get _ _ _ ht, ← List.min?_eq_head? hSort]
  change some (keys.min?.getD s) = some x ↔ _
  cases he : keys.min? with
  | none =>
    have hNil : keys = [] := by
      by_contra h
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_iff.mpr h)
      simp [he] at hz
    refine ⟨fun h => (hx.ne' (Option.some.inj h)).elim, fun h => ?_⟩
    have hm := (hKey x).mpr ⟨hx,h.1⟩
    simp [hNil] at hm
  | some z =>
    simp only [Option.getD_some, Option.some.injEq]
    constructor
    · rintro rfl
      obtain ⟨hm,hu⟩ := List.min?_eq_some_iff.mp he
      exact ⟨((hKey z).mp hm).2,fun w hw hW => hu w ((hKey w).mpr ⟨hw,hW⟩)⟩
    · rintro ⟨hX,hu⟩
      obtain ⟨hm,hl⟩ := List.min?_eq_some_iff.mp he
      obtain ⟨hz,hZ⟩ := (hKey z).mp hm
      exact le_antisymm (hl x ((hKey x).mpr ⟨hx,hX⟩)) (hu z hz hZ)

private theorem heads_min_le {s t k : ℕ} {endpoint : ℕ → Option ℕ} (ht : t < s) (hk : k < s) (h : endpoint k = some t) :
    ∃ x ≤ k, (bucketHeads s (bucket s (fun x => (endpoint x).getD s) (List.range s)).out)[t]? = some x := by
  let keys := (List.range s).filter (fun z => decide ((endpoint z).getD s = t))
  have hK : k ∈ keys := by simp [keys,hk,h]
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem hK)
  have hSort : keys.Pairwise (fun a b => min a b = a) :=
    (List.pairwise_lt_range.filter _).imp (fun h => min_eq_left h.le)
  refine ⟨x,(List.min?_eq_some_iff.mp hx).2 k hK,?_⟩
  rw [bucketHeads, List.getElem?_ofFn, dite_eq_left ht, bucket_get _ _ _ ht, ← List.min?_eq_head? hSort]
  simp [hx]

theorem prefixTable_lookup {s x y : ℕ} {endpoint : ℕ → Option ℕ} (hx : x < s) (hy : y < s) :
    (prefixTable s endpoint).out.getD y none = some x ↔
      (∃ t ≤ y, endpoint x = some t) ∧ ∀ z < s, (∃ t ≤ y, endpoint z = some t) → x ≤ z := by
  rw [scanned_value hy]
  let heads := bucketHeads s (bucket s (fun x => (endpoint x).getD s) (List.range s)).out
  change decode s ((heads.take (y+1)).foldl min s) = some x ↔ _
  have hDecode {q : ℕ} : decode s q = some x ↔ q = x := by
    unfold decode
    split <;> simp_all
    omega
  rw [hDecode,foldl_min_characterize _ _ _ hx]
  have hIn {a : ℕ} : a ∈ heads.take (y+1) ↔ ∃ j ≤ y, heads[j]? = some a := by
    rw [List.mem_iff_getElem?]
    constructor
    · rintro ⟨j,h⟩
      have hj : j < (heads.take (y+1)).length := (List.getElem?_eq_some_iff.mp h).choose
      have hJ : j < y+1 := hj.trans_le (List.length_take_le _ _)
      exact ⟨j,Nat.le_of_lt_succ hJ,by simpa only [List.getElem?_take_of_lt hJ] using h⟩
    · rintro ⟨j,hj,h⟩
      exact ⟨j,by simpa only [List.getElem?_take_of_lt (Nat.lt_succ_of_le hj)] using h⟩
  constructor
  · rintro ⟨hm,hu⟩
    obtain ⟨j,hj,hJ⟩ := hIn.mp hm
    have hA := (heads_at (hj.trans_lt hy) hx).mp hJ
    refine ⟨⟨j,hj,hA.1⟩,?_⟩
    rintro z hz ⟨t,ht,hZ⟩
    obtain ⟨b,hb,hB⟩ := heads_min_le (ht.trans_lt hy) hz hZ
    exact (hu b (hIn.mpr ⟨t,ht,hB⟩)).trans hb
  · rintro ⟨⟨j,hj,hJ⟩,hu⟩
    refine ⟨hIn.mpr ⟨j,hj,(heads_at (hj.trans_lt hy) hx).mpr ⟨hJ,?_⟩⟩,?_⟩
    · exact fun z hz ht => hu z hz ⟨j,hj,ht⟩
    · intro b hm
      by_cases hb : b < s
      · obtain ⟨t,ht,hT⟩ := hIn.mp hm
        exact hu b hb ⟨t,ht,((heads_at (ht.trans_lt hy) hb).mp hT).1⟩
      · exact hx.le.trans (Nat.le_of_not_gt hb)

theorem prefixTable_bounded {s x y : ℕ} {endpoint : ℕ → Option ℕ} (hy : y < s)
    (h : (prefixTable s endpoint).out.getD y none = some x) : x < s := by
  rw [scanned_value hy] at h
  unfold decode at h
  split at h
  · rename_i hBound
    simpa [Option.some.inj h] using hBound
  · contradiction

def reflect (s x : ℕ) : ℕ := s - 1 - x

private theorem reflect_lt {s x : ℕ} (hx : x < s) : reflect s x < s := by unfold reflect; omega

private theorem reflect_inv {s x : ℕ} (hx : x < s) : reflect s (reflect s x) = x := by unfold reflect; omega

private theorem reflect_le {s x y : ℕ} (hx : x < s) (hy : y < s) :
    reflect s x ≤ reflect s y ↔ y ≤ x := by unfold reflect; omega

def reflected (s : ℕ) (endpoint : ℕ → Option ℕ) (x : ℕ) : Option ℕ :=
  (endpoint (reflect s x)).bind (fun y => if y < s then some (reflect s y) else none)

def suffixTable (s : ℕ) (endpoint : ℕ → Option ℕ) : Counted (Array (Option ℕ)) :=
  let T := prefixTable s (reflected s endpoint)
  ⟨Array.ofFn (fun i : Fin s => (T.out.getD (reflect s i.val) none).map (reflect s)),
    T.steps + 8*s + 4⟩

theorem suffixTable_steps (s : ℕ) (endpoint : ℕ → Option ℕ) :
    (suffixTable s endpoint).steps = 52*s + 16 := by
  simp only [suffixTable,prefixTable_steps]
  omega

private theorem reflected_apply {s x y : ℕ} {endpoint : ℕ → Option ℕ} (hx : x < s) (hy : y < s) :
    reflected s endpoint (reflect s x) = some (reflect s y) ↔ endpoint x = some y := by
  rw [reflected,reflect_inv hx]
  constructor
  · intro h
    obtain ⟨z,hZ,he⟩ := Option.bind_eq_some_iff.mp h
    split at he
    · rename_i hz
      have hEq := congrArg (reflect s) (Option.some.inj he)
      simp only [reflect_inv hy,reflect_inv hz] at hEq
      simpa only [hEq] using hZ
    · contradiction
  · intro h
    simp [h,hy]

theorem suffixTable_lookup {s x y : ℕ} {endpoint : ℕ → Option ℕ} (hx : x < s) (hy : y < s) :
    (suffixTable s endpoint).out.getD x none = some y ↔
      (∃ t < s, x ≤ t ∧ endpoint y = some t) ∧
      ∀ z < s, (∃ t < s, x ≤ t ∧ endpoint z = some t) → z ≤ y := by
  have hGet : (suffixTable s endpoint).out.getD x none =
      ((prefixTable s (reflected s endpoint)).out.getD (reflect s x) none).map (reflect s) := by
    change (Array.ofFn (fun i : Fin s =>
      ((prefixTable s (reflected s endpoint)).out.getD (reflect s i.val) none).map (reflect s))).getD x none = _
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hx]
    rfl
  rw [hGet]
  let v := (prefixTable s (reflected s endpoint)).out.getD (reflect s x) none
  have hV : v.map (reflect s) = some y ↔ v = some (reflect s y) := by
    constructor
    · intro h
      cases he : v with
      | none => simp [he] at h
      | some z =>
        have hz : z < s := prefixTable_bounded (reflect_lt hx) he
        have ht : reflect s z = y := by simpa [he] using h
        have hf := congrArg (reflect s) ht
        simp only [reflect_inv hz] at hf
        simp [hf]
    · intro h
      simp [h,reflect_inv hy]
  change v.map (reflect s) = some y ↔ _
  rw [hV]
  change (prefixTable s (reflected s endpoint)).out.getD (reflect s x) none = some (reflect s y) ↔ _
  rw [prefixTable_lookup (reflect_lt hy) (reflect_lt hx)]
  have hWitness {z : ℕ} (hz : z < s) :
      (∃ t ≤ reflect s x, reflected s endpoint (reflect s z) = some t) ↔
        ∃ t < s, x ≤ t ∧ endpoint z = some t := by
    constructor
    · rintro ⟨t,ht,hT⟩
      have ht' : t < s := ht.trans_lt (reflect_lt hx)
      have he : reflected s endpoint (reflect s z) = some (reflect s (reflect s t)) := by
        simpa only [reflect_inv ht'] using hT
      have hOrd : x ≤ reflect s t := (reflect_le (reflect_lt ht') hx).mp
        (by simpa only [reflect_inv ht'] using ht)
      exact ⟨reflect s t,reflect_lt ht',hOrd,(reflected_apply hz (reflect_lt ht')).mp he⟩
    · rintro ⟨t,ht,hT,he⟩
      exact ⟨reflect s t,(reflect_le ht hx).mpr hT,(reflected_apply hz ht).mpr he⟩
  rw [hWitness hy]
  constructor
  · rintro ⟨hY,hu⟩
    exact ⟨hY,fun z hz hZ => (reflect_le hy hz).mp (hu (reflect s z) (reflect_lt hz) ((hWitness hz).mpr hZ))⟩
  · rintro ⟨hY,hu⟩
    refine ⟨hY,?_⟩
    intro z hz hZ
    have hh : ∃ t ≤ reflect s x, reflected s endpoint (reflect s (reflect s z)) = some t := by
      simpa only [reflect_inv hz] using hZ
    have hLe := hu (reflect s z) (reflect_lt hz) ((hWitness (reflect_lt hz)).mp hh)
    simpa only [reflect_inv hz] using (reflect_le hy (reflect_lt hz)).mpr hLe

def install (A : Arrays) : Counted Arrays :=
  let a := prefixTable A.side A.f
  let b := suffixTable A.side A.g
  ⟨{ A with firstAcrossLeft := a.out, lastAcrossRight := b.out }, a.steps + b.steps + 4⟩

theorem install_steps (A : Arrays) : (install A).steps = 96*A.side + 32 := by
  simp only [install,prefixTable_steps,suffixTable_steps]
  omega

end ConvexLean.CutSchedule.Extremes
