import ConvexLean.Spec
import ConvexLean.Cost

/-! Greedy convex covers, with a largest-subset solver on each remaining
    list. The charging proof compares the result with any cover. -/
namespace ConvexLean.ConvexCover

open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n}

abbrev VertexSet (n : ℕ) := Finset (Fin n)
abbrev Polygon (n : ℕ) := List (Fin n)

def Covers (P : Input n) (s : VertexSet n) (blocks : List (VertexSet n)) : Prop :=
  (∀ b ∈ blocks, InConvexPosition (pts P b)) ∧ ∀ x ∈ s, ∃ b ∈ blocks, x ∈ b

theorem Covers.restrict {s t : VertexSet n} {blocks : List (VertexSet n)} (h : Covers P s blocks)
    (hSub : t ⊆ s) : Covers P t blocks :=
  ⟨h.1,fun x hx => h.2 x (hSub hx)⟩

theorem position_subset {s t : VertexSet n} (h : InConvexPosition (pts P t)) (hSub : s ⊆ t) :
    InConvexPosition (pts P s) := by
  apply (position_iff _).mpr
  have hImg : pts P s ⊆ pts P t := Set.image_mono hSub
  intro x hx hHull
  exact (position_iff _).mp h x (hImg hx) (convexHull_mono (Set.sdiff_subset_sdiff_left hImg) hHull)

theorem position_singleton (P : Input n) (i : Fin n) : InConvexPosition (pts P {i}) := by
  rw [position_iff]
  simp [pts]

/-- Sum of intersection sizes dominates coverage, even for overlapping covers. -/
theorem cover_mass {s : VertexSet n} {blocks : List (VertexSet n)}
    (h : ∀ x ∈ s, ∃ b ∈ blocks, x ∈ b) : s.card ≤ (blocks.map fun b => (s ∩ b).card).sum := by
  let counted := blocks.flatMap fun b => (s ∩ b).toList
  have hSub : s ⊆ counted.toFinset := by
    intro x hx
    obtain ⟨b,hb,hx'⟩ := h x hx
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨b,hb,Finset.mem_toList.mpr (Finset.mem_inter.mpr ⟨hx,hx'⟩)⟩)
  have hLen : counted.length = (blocks.map fun b => (s ∩ b).card).sum := by
    simp [counted,List.length_flatMap]
  rw [← hLen]
  exact (Finset.card_le_card hSub).trans (List.toFinset_card_le counted)

structure BestOn (P : Input n) (s : VertexSet n) (chosen : Polygon n) : Prop where
  nodup : chosen.Nodup
  subset : chosen.toFinset ⊆ s
  valid : InConvexPosition (pts P chosen.toFinset)
  best : ∀ t : VertexSet n, t ⊆ s → InConvexPosition (pts P t) → t.card ≤ chosen.length

theorem BestOn.length_pos {s : VertexSet n} {chosen : Polygon n} (h : BestOn P s chosen)
    (hs : s.Nonempty) : 0 < chosen.length := by
  obtain ⟨x,hx⟩ := hs
  have hK := h.best {x} (Finset.singleton_subset_iff.mpr hx) (position_singleton P x)
  simpa [Nat.succ_le_iff] using hK

structure Oracle (P : Input n) where
  choose : (remaining : Polygon n) → remaining.Nodup → Counted (Polygon n)
  correct : ∀ remaining h, BestOn P remaining.toFinset (choose remaining h).out

private def probe (i : Fin n) : Polygon n → Counted Bool
  | [] => ⟨false,2⟩
  | j :: tail =>
    if i = j then ⟨true,6⟩ else
      let p := probe i tail
      ⟨p.out,p.steps+6⟩

private theorem probe_out (i : Fin n) (xs : Polygon n) : (probe i xs).out = decide (i ∈ xs) := by
  induction xs with
  | nil => simp [probe]
  | cons j tail ih => by_cases h : i = j <;> simp [probe,h,ih]

private theorem probe_steps (i : Fin n) (xs : Polygon n) : (probe i xs).steps ≤ 6*(xs.length+1) := by
  induction xs with
  | nil => simp [probe]
  | cons j tail ih =>
    by_cases h : i = j <;> simp only [probe,h,ite_true,ite_false,List.length_cons] <;> omega

def trimScan (chosen : Polygon n) : Polygon n → Counted (Polygon n)
  | [] => ⟨[],2⟩
  | i :: tail =>
    let p := probe i chosen
    let t := trimScan chosen tail
    ⟨if p.out then t.out else i :: t.out,p.steps+t.steps+8⟩

theorem trimScan_out (chosen xs : Polygon n) :
    (trimScan chosen xs).out = xs.filter fun i => decide (i ∉ chosen) := by
  induction xs with
  | nil => rfl
  | cons i tail ih => by_cases h : i ∈ chosen <;> simp [trimScan,probe_out,ih,h]

theorem trimScan_steps (chosen xs : Polygon n) :
    (trimScan chosen xs).steps ≤ xs.length*(6*(chosen.length+1)+8)+2 := by
  induction xs with
  | nil => simp [trimScan]
  | cons i tail ih =>
    have h := probe_steps i chosen
    simp only [trimScan,List.length_cons,Nat.add_mul,one_mul]
    omega

def trim (xs chosen : Polygon n) : Polygon n := (trimScan chosen xs).out

theorem trim_finset (xs chosen : Polygon n) : (trim xs chosen).toFinset = xs.toFinset \ chosen.toFinset := by
  ext x
  simp [trim,trimScan_out]

theorem trim_nodup {xs : Polygon n} (h : xs.Nodup) (chosen : Polygon n) : (trim xs chosen).Nodup := by
  rw [trim,trimScan_out]
  exact h.filter _

theorem trim_length {xs chosen : Polygon n} (hx : xs.Nodup) (h : BestOn P xs.toFinset chosen) :
    (trim xs chosen).length + chosen.length = xs.length := by
  have hh := Finset.card_sdiff_add_card_eq_card h.subset
  rwa [← trim_finset,List.toFinset_card_of_nodup (trim_nodup hx chosen),
    List.toFinset_card_of_nodup h.nodup,List.toFinset_card_of_nodup hx] at hh

theorem nonempty_toFinset {xs : Polygon n} (h : 0 < xs.length) : xs.toFinset.Nonempty := by
  cases xs with
  | nil => simp at h
  | cons x xs => exact ⟨x,List.mem_toFinset.mpr List.mem_cons_self⟩

def roundOverhead (r : ℕ) : ℕ := 32*(r+1)^2

theorem round_overhead_bounds {xs chosen : Polygon n} (h : chosen.length ≤ xs.length) :
    (trimScan chosen xs).steps+8*(xs.length+1) ≤ roundOverhead xs.length := by
  let r := xs.length
  have hTotal := trimScan_steps chosen xs
  have hMul := Nat.mul_le_mul_left r
    (show 6*(chosen.length+1)+8 ≤ 6*(r+1)+8 from by dsimp [r]; omega)
  have hEq : roundOverhead r = r*(6*(r+1)+8)+2+8*(r+1)+(26*r*r+42*r+22) := by
    unfold roundOverhead
    ring
  change (trimScan chosen xs).steps+8*(r+1) ≤ roundOverhead r
  change (trimScan chosen xs).steps ≤ r*(6*(chosen.length+1)+8)+2 at hTotal
  rw [hEq]
  omega

/-- Inspect the compact list of remaining indices. Deletion uses a list scan
    testing membership in the chosen polygon, charged by the quadratic allowance. -/
def run (O : Oracle P) (xs : Polygon n) (hx : xs.Nodup) : Counted (List (Polygon n)) :=
  if hn : 0 < xs.length then
    let pick := O.choose xs hx
    have _hPos : 0 < pick.out.length := (O.correct xs hx).length_pos (nonempty_toFinset hn)
    let next := run O (trim xs pick.out) (trim_nodup hx pick.out)
    ⟨pick.out :: next.out,pick.steps+roundOverhead xs.length+next.steps⟩
  else ⟨[],2⟩
termination_by xs.length
decreasing_by
  have h := trim_length hx (O.correct xs hx)
  have hp : 0 < (O.choose xs hx).out.length := _hPos
  omega

theorem run_covers (O : Oracle P) (xs : Polygon n) (hx : xs.Nodup) :
    Covers P xs.toFinset ((run O xs hx).out.map List.toFinset) := by
  rw [run]
  split
  · rename_i hn
    let out := (O.choose xs hx).out
    have hPick := O.correct xs hx
    have hNext := run_covers O (trim xs out) (trim_nodup hx out)
    refine ⟨?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact hPick.valid
      · exact hNext.1 c hm
    · intro x hX
      by_cases hp : x ∈ out.toFinset
      · exact ⟨_,List.mem_cons_self,hp⟩
      · have ht : x ∈ (trim xs out).toFinset := by
          rw [trim_finset]
          exact Finset.mem_sdiff.mpr ⟨hX,hp⟩
        obtain ⟨b,hb,hMem⟩ := hNext.2 x ht
        exact ⟨b,List.mem_cons_of_mem _ hb,hMem⟩
  · rename_i hn
    have he : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he,Covers]
termination_by xs.length
decreasing_by
  have h := trim_length hx (O.correct xs hx)
  have hp := (O.correct xs hx).length_pos (nonempty_toFinset (by assumption))
  omega

theorem run_total_sizes (O : Oracle P) (xs : Polygon n) (hx : xs.Nodup) :
    ((run O xs hx).out.map List.length).sum = xs.length := by
  rw [run]
  split
  · rename_i hn
    let out := (O.choose xs hx).out
    have h := trim_length hx (O.correct xs hx)
    have hTail := run_total_sizes O (trim xs out) (trim_nodup hx out)
    change out.length+((run O (trim xs out) _).out.map List.length).sum = xs.length
    rw [hTail,Nat.add_comm]
    exact h
  · rename_i hn
    change 0 = xs.length
    omega
termination_by xs.length
decreasing_by
  have h := trim_length hx (O.correct xs hx)
  have hp := (O.correct xs hx).length_pos (nonempty_toFinset (by assumption))
  omega

def solve (O : Oracle P) : Counted (List (Polygon n)) :=
  run O (List.finRange n) (List.nodup_finRange n)

theorem solve_covers (O : Oracle P) : Covers P Finset.univ ((solve O).out.map List.toFinset) := by
  simpa [solve] using run_covers O (List.finRange n) (List.nodup_finRange n)

private theorem cover_exists (P : Input n) : ∃ k, ∃ blocks : List (VertexSet n),
    blocks.length = k ∧ Covers P Finset.univ blocks := by
  let blocks : List (VertexSet n) := (List.finRange n).map fun i => {i}
  refine ⟨blocks.length,blocks,rfl,?_,?_⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact position_singleton P i
  · intro x _
    exact ⟨{x},List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩,Finset.mem_singleton_self x⟩

def minimum (P : Input n) : ℕ := by
  classical
  exact Nat.find (cover_exists P)

theorem minimum_spec (P : Input n) : ∃ blocks : List (VertexSet n),
    blocks.length = minimum P ∧ Covers P Finset.univ blocks := by
  classical
  exact Nat.find_spec (cover_exists P)

theorem minimum_le {blocks : List (VertexSet n)} (h : Covers P Finset.univ blocks) :
    minimum P ≤ blocks.length := by
  classical
  exact Nat.find_min' (cover_exists P) ⟨blocks,rfl,h⟩

def maximum (O : Oracle P) : ℕ := (O.choose (List.finRange n) (List.nodup_finRange n)).out.length

theorem maximum_spec (O : Oracle P) {t : VertexSet n} (ht : InConvexPosition (pts P t)) :
    t.card ≤ maximum O :=
  (O.correct _ _).best t (fun i _ => List.mem_toFinset.mpr (List.mem_finRange i)) ht

theorem maximum_attained (O : Oracle P) :
    ∃ t : VertexSet n, t.card = maximum O ∧ InConvexPosition (pts P t) := by
  let out := (O.choose (List.finRange n) (List.nodup_finRange n)).out
  have h := O.correct (List.finRange n) (List.nodup_finRange n)
  exact ⟨out.toFinset,List.toFinset_card_of_nodup h.nodup,h.valid⟩

end
end ConvexLean.ConvexCover
