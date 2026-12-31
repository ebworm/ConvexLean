import ConvexLean.VisibleReach
import ConvexLean.VisibleHierarchyCosts

/-! The actual active cuts for one vertex satisfy the hypotheses of the
    telescoping reach ledger. The ledger uses the cut height; the time
    grid adds at most a constant number of levels. -/

namespace ConvexLean.CutSchedule.VisibleVertexCharges

open DyadicCuts OrderedGraph CutAmortization OccupiedCells VisibleGroupCosts
open scoped BigOperators

inductive Side
  | left | right
  deriving DecidableEq

def origin {H : ℕ} (b : Side) (i : CutIndex H) : ℕ :=
  match b with
  | .left => base i
  | .right => base i+side i

def active (b : Side) (A : Arrays) (first : ℕ → ℕ) : Finset ℕ :=
  match b with
  | .left => leftActive A
  | .right => rightActive A first

def reach (b : Side) (A : Arrays) (x : ℕ) : ℕ :=
  match b with
  | .left => leftReach A x
  | .right => rightReach A x

def distance (b : Side) (side x : ℕ) : ℕ :=
  match b with
  | .left => side-x
  | .right => x+1

def Seen {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n) (b : Side)
    (u : ℕ) (i : CutIndex H) : Prop :=
  origin b i ≤ u ∧ u-origin b i ∈ active b (tables i) (VisibleOffset.localFirst i first)

instance {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n) (b : Side) (u : ℕ)
    (i : CutIndex H) : Decidable (Seen tables first b u i) := by unfold Seen; infer_instance

theorem active_lt {b : Side} {A : Arrays} {first : ℕ → ℕ} {x : ℕ} (hx : x ∈ active b A first) :
    x < A.side := by
  cases b <;> exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1

theorem seen_left {n H : ℕ} {tables : CutIndex H → Arrays} {first : Fin n → Fin n} {i : CutIndex H}
    (hs : (tables i).side = side i) {u : ℕ} (h : Seen tables first .left u i) :
    u ∈ (Offset.cut (base i) (side i)).left := by
  have hx := active_lt h.2
  have hLo : base i ≤ u := h.1
  change u-base i < (tables i).side at hx
  rw [hs] at hx
  exact Finset.mem_Ico.mpr ⟨hLo, by omega⟩

theorem seen_right {n H : ℕ} {tables : CutIndex H → Arrays} {first : Fin n → Fin n} {i : CutIndex H}
    (hs : (tables i).side = side i) {u : ℕ} (h : Seen tables first .right u i) :
    u ∈ (Offset.cut (base i) (side i)).right := by
  have hx := active_lt h.2
  change u-(base i+side i) < (tables i).side at hx
  rw [hs] at hx
  have hlo : base i+side i ≤ u := h.1
  exact Finset.mem_Ico.mpr ⟨hlo, by omega⟩

theorem seen_left_edge {n H : ℕ} {tables : CutIndex H → Arrays} {first : Fin n → Fin n}
    {i : CutIndex H} {G : OrderedGraph ℕ} (hs : (tables i).side = side i)
    (hM : Offset.Models G (base i) (tables i)) {u : ℕ} (h : Seen tables first .left u i) :
    ∃ v ∈ (Offset.cut (base i) (side i)).right, G.edge u v := by
  let x := u-base i
  have hx : x ∈ leftActive (tables i) := h.2
  obtain ⟨hy, hx', hf⟩ := leftPair_valid hx
  let y := (leftPair (tables i) x).1
  have hF := (hM.first hx' hy).mp hf
  have hE := G.firstAcross_mem hF
  rw [hs] at hE
  have he : base i+x = u := Nat.add_sub_of_le h.1
  change base i+side i+y ∈ (Offset.cut (base i) (side i)).right ∧ G.edge (base i+x) (base i+side i+y) at hE
  rw [he] at hE
  exact ⟨base i+side i+y,hE⟩

theorem seen_right_edge {n H : ℕ} {tables : CutIndex H → Arrays} {first : Fin n → Fin n}
    {i : CutIndex H} {G : OrderedGraph ℕ} (hs : (tables i).side = side i)
    (hM : Offset.Models G (base i) (tables i)) {u : ℕ} (h : Seen tables first .right u i) :
    ∃ v ∈ (Offset.cut (base i) (side i)).left, G.edge v u := by
  let x := u-(base i+side i)
  have hx : x ∈ rightActive (tables i) (VisibleOffset.localFirst i first) := h.2
  obtain ⟨hy, hg, _, hG⟩ := rightPair_valid hx
  let y := (rightPair (tables i) x).2
  have hL := (hM.last hG hy).mp hg
  have hE := G.lastAcross_mem hL
  rw [hs] at hE
  have he : base i+side i+x = u := Nat.add_sub_of_le h.1
  change _ ∈ _ ∧ G.edge _ (base i+side i+x) at hE
  rw [he] at hE
  exact ⟨base i+y,hE⟩

def visit {H : ℕ} (tables : CutIndex H → Arrays) (b : Side) (u : ℕ) (i : CutIndex H) : Visit where
  height := i.1.val
  reach := min (side i) (reach b (tables i) (u-origin b i))
  distance := min (side i) (max 1 (distance b (side i) (u-origin b i)))
  reach_pos := Nat.lt_min.mpr ⟨Nat.pow_pos (by decide), by cases b <;> simp [reach,leftReach,rightReach]⟩
  reach_le := min_le_left _ _
  distance_pos := Nat.lt_min.mpr ⟨Nat.pow_pos (by decide), by omega⟩
  distance_le := min_le_left _ _

theorem reach_transfer {n H : ℕ} {tables : CutIndex H → Arrays} {first : Fin n → Fin n}
    {G : OrderedGraph ℕ} (hs : ∀ i, (tables i).side = side i)
    (hM : ∀ i, Offset.Models G (base i) (tables i)) {b : Side} {i j : CutIndex H} {u : ℕ}
    (hIJ : i.1.val < j.1.val) (hi : Seen tables first b u i) (hj : Seen tables first b u j) :
    (visit tables b u i).distance ≤ (visit tables b u j).reach := by
  have hSide : side i ≤ side j := Nat.pow_le_pow_right (by decide) hIJ.le
  apply Nat.le_min.mpr
  constructor
  · exact (visit tables b u i).distance_le.trans hSide
  · cases b with
    | left =>
      obtain ⟨v,hv,he⟩ := seen_left_edge (hs i) (hM i) hi
      have hReach := VisibleReach.left_transfer hIJ (hs j) (hM j) (seen_left (hs i) hi) (seen_left (hs j) hj) hv he
      have hLo : base i ≤ u := hi.1
      have hHi := (Finset.mem_Ico.mp (seen_left (hs i) hi)).2
      change min (side i) (max 1 (side i - (u-base i))) ≤ leftReach (tables j) (u-base j)
      have hh : 1 ≤ base i+side i-u := by omega
      have he' : side i-(u-base i) = base i+side i-u := by omega
      rw [he', max_eq_right hh]
      exact (min_le_right _ _).trans hReach
    | right =>
      obtain ⟨v,hv,he⟩ := seen_right_edge (hs i) (hM i) hi
      have hReach := VisibleReach.right_transfer hIJ (hs j) (hM j) (seen_right (hs i) hi) (seen_right (hs j) hj) hv he
      change min (side i) (max 1 (u-(base i+side i)+1)) ≤ rightReach (tables j) (u-(base j+side j))
      rw [max_eq_right (by omega)]
      exact (min_le_right _ _).trans hReach

def activeCuts {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n) (b : Side)
    (u : ℕ) : List (CutIndex H) :=
  (VisibleHierarchy.cutList H).filter fun i => decide (Seen tables first b u i)

theorem mem_activeCuts {n H : ℕ} {tables : CutIndex H → Arrays} {first : Fin n → Fin n} {b : Side}
    {u : ℕ} {i : CutIndex H} :
    i ∈ activeCuts tables first b u ↔ Seen tables first b u i := by
  simp [activeCuts, VisibleHierarchy.cutList_mem]

private theorem cutList_heights (H : ℕ) :
    (VisibleHierarchy.cutList H).Pairwise (fun i j => i.1.val ≤ j.1.val) := by
  rw [VisibleHierarchy.cutList,List.flatMap_def,List.pairwise_flatten]
  constructor
  · intro row hm
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hm
    rw [List.pairwise_map]
    exact List.pairwise_of_forall_mem_list (fun _ _ _ _ => Nat.le_refl _)
  · rw [List.pairwise_map]
    apply (List.pairwise_le_finRange H).imp
    intro h k hLe i hi j hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    exact hLe

private theorem cut_eq_of_height {H : ℕ} {i j : CutIndex H} {u : ℕ}
    (hi : base i ≤ u ∧ u < base i + side i + side i)
    (hj : base j ≤ u ∧ u < base j + side j + side j)
    (hHeight : i.1.val = j.1.val) : i = j := by
  have hB : base i = base j := (VisibleReach.base_eq i hi).symm.trans (by
    rw [hHeight]
    exact VisibleReach.base_eq j hj)
  obtain ⟨h,a⟩ := i
  obtain ⟨k,b⟩ := j
  have he : h = k := Fin.ext hHeight
  subst k
  have hMul : (2*a.val)*2^h.val = (2*b.val)*2^h.val := hB
  have hn := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hMul
  have hAB : a = b := Fin.ext (by omega)
  cases hAB
  rfl

theorem activeCuts_height_strict {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) (b : Side) (u : ℕ) :
    (activeCuts tables first b u).Pairwise (fun i j => i.1.val < j.1.val) := by
  have h1 : (activeCuts tables first b u).Pairwise (fun i j => i.1.val ≤ j.1.val) :=
    (cutList_heights H).filter _
  have h2 : (activeCuts tables first b u).Nodup := (VisibleHierarchy.cutList_nodup H).filter _
  apply (h1.and h2).imp_of_mem
  intro i j hi hj h
  apply lt_of_le_of_ne h.1
  intro he
  have hi' := mem_activeCuts.mp hi
  have hj' := mem_activeCuts.mp hj
  apply h.2
  cases b with
  | left =>
    obtain ⟨hLo,hHi⟩ := Finset.mem_Ico.mp (seen_left (hs i) hi')
    obtain ⟨hLo',hHi'⟩ := Finset.mem_Ico.mp (seen_left (hs j) hj')
    exact cut_eq_of_height ⟨hLo,by omega⟩ ⟨hLo',by omega⟩ he
  | right =>
    obtain ⟨hLo,hHi⟩ := Finset.mem_Ico.mp (seen_right (hs i) hi')
    obtain ⟨hLo',hHi'⟩ := Finset.mem_Ico.mp (seen_right (hs j) hj')
    exact cut_eq_of_height ⟨by omega,hHi⟩ ⟨by omega,hHi'⟩ he

theorem padHeight_pow_le (h : ℕ) : OfflineTimeTree.padHeight (2^h) ≤ h+3 := by
  have hp : 0 < (2 : ℕ)^h := Nat.pow_pos (by decide)
  have hn : 6*(2 : ℕ)^h-1 ≠ 0 := by omega
  have hh : 6*(2 : ℕ)^h-1 < 2^(h+3) := by
    rw [Nat.pow_add]
    change 6*(2 : ℕ)^h-1 < 2^h*8
    omega
  simpa [OfflineTimeTree.padHeight,hp.ne'] using Nat.succ_le_of_lt ((Nat.log2_lt hn).mpr hh)

theorem cost_padding {H : ℕ} (tables : CutIndex H → Arrays) (hs : ∀ i, (tables i).side = side i)
    (b : Side) (u : ℕ) (i : CutIndex H) :
    spanClass (VisibleSweep.height (tables i)) (reach b (tables i) (u-origin b i)) ≤
      (visit tables b u i).cost + 3 := by
  have hP : VisibleSweep.height (tables i) ≤ i.1.val+3 := by
    simpa [VisibleSweep.height,hs,side] using padHeight_pow_le i.1.val
  let c := (visit tables b u i).reach
  let r := reach b (tables i) (u-origin b i)
  have hc : 0 < c := (visit tables b u i).reach_pos
  have hc' : c ≤ r := min_le_right _ _
  have hr : 0 < r := hc.trans_le hc'
  have hLog : c.log2 ≤ r.log2 := (Nat.le_log2 hr.ne').mpr ((Nat.log2_self_le hc.ne').trans hc')
  change VisibleSweep.height (tables i) - r.log2 ≤ i.1.val-c.log2+3
  omega

private theorem residuals_bound (vs : List Visit) : distanceCharges vs ≤ (vs.map Visit.residual).sum := by
  induction vs with
  | nil => simp [distanceCharges]
  | cons v vs ih =>
    cases vs with
    | nil => simp [distanceCharges]
    | cons w ws =>
      change v.residual + distanceCharges (w :: ws) ≤ v.residual + ((w :: ws).map Visit.residual).sum
      exact Nat.add_le_add_left ih _

theorem per_vertex {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    {G : OrderedGraph ℕ} (hs : ∀ i, (tables i).side = side i)
    (hM : ∀ i, Offset.Models G (base i) (tables i)) (b : Side) (u : ℕ) :
    let cuts := activeCuts tables first b u
    let v := visit tables b u
    (cuts.map fun i => spanClass (VisibleSweep.height (tables i)) (reach b (tables i) (u-origin b i))).sum ≤
      H + 3*cuts.length + (cuts.map fun i => (v i).residual).sum := by
  intro cuts v
  let vs := cuts.map v
  have hPair : cuts.Pairwise (fun i j => (v i).distance ≤ (v j).reach) := by
    apply (activeCuts_height_strict tables first hs b u).imp_of_mem
    intro i j hi hj h
    exact reach_transfer hs hM h (mem_activeCuts.mp hi) (mem_activeCuts.mp hj)
  have hChain : vs.IsChain (fun a b => a.distance ≤ b.reach) :=
    (hPair.map v (fun _ _ h => h)).isChain
  have hHs : ∀ w ∈ vs, w.height ≤ H := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact i.1.isLt.le
  have hBound := (vertex_charge_le H vs hHs hChain).trans (Nat.add_le_add_left (residuals_bound vs) H)
  have hPadAux (cs : List (CutIndex H)) :
      (cs.map fun i => spanClass (VisibleSweep.height (tables i)) (reach b (tables i) (u-origin b i))).sum ≤
        ((cs.map v).map Visit.cost).sum + 3*cs.length := by
    induction cs with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
      have hi := cost_padding tables hs b u i
      change _ ≤ (v i).cost+3 at hi
      omega
  have hPad := hPadAux cuts
  change _ ≤ (vs.map Visit.cost).sum + 3*cuts.length at hPad
  have hOld : (vs.map Visit.cost).sum ≤ H + (cuts.map fun i => (v i).residual).sum := by
    exact hBound.trans_eq (by simp only [vs,List.map_map]; rfl)
  omega

end ConvexLean.CutSchedule.VisibleVertexCharges
