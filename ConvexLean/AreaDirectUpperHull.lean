import ConvexLean.AreaDirectUpperSite
import ConvexLean.AreaOrderedMergeFold
import ConvexLean.AreaUpperSiteOrder

/-! Build an upper hull directly by testing each site and pair in the original input. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

private def candidateNeighbor (sites : List Lift) (a b : Lift) : Bool :=
  if a.1.1 = b.1.1 then false else (findUpperEdge sites a b).out.isSome

private def directNeighbors (sites : List Lift) (a : Lift) : Counted (List Lift) :=
  ⟨sites.filter (candidateNeighbor sites a), (66 * sites.length + 76) * sites.length + 4⟩

theorem directNeighbors_charged (sites : List Lift) (a : Lift) :
    ((sites.map fun b => if a.1.1 = b.1.1 then 8 else (findUpperEdge sites a b).steps + 20).sum) + 4 ≤
      (directNeighbors sites a).steps := by
  let fee (b : Lift) := if a.1.1 = b.1.1 then 8 else (findUpperEdge sites a b).steps + 20
  have hFee (b : Lift) (hb : b ∈ sites) : fee b ≤ 66 * sites.length + 76 := by
    by_cases h : a.1.1 = b.1.1
    · simp [fee, h]
    · have hCost := (findUpperEdge_verified sites a b hb h).1
      simp only [fee, ite_eq_right h]
      omega
  have hSum (xs : List Lift) (hs : ∀ b ∈ xs, b ∈ sites) :
      (xs.map fee).sum ≤ (66 * sites.length + 76) * xs.length := by
    induction xs with
    | nil => simp
    | cons b bs ih =>
      have hB := hFee b (hs b List.mem_cons_self)
      have hRest := ih (fun c hc => hs c (List.mem_cons_of_mem _ hc))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      omega
  exact Nat.add_le_add_right (hSum sites (fun _ h => h)) 4

private theorem directNeighbors_exact (sites : List Lift) (a b : Lift) (ha : a ∈ sites)
    (hX : Set.InjOn (fun z : Lift => z.1.1) {w | w ∈ sites}) :
    b ∈ (directNeighbors sites a).out ↔ b ∈ sites ∧ b ≠ a ∧ UpperHullEdge {w | w ∈ sites} a b := by
  change b ∈ sites.filter (candidateNeighbor sites a) ↔ _
  rw [List.mem_filter]
  constructor
  · rintro ⟨hb, h⟩
    by_cases he : a.1.1 = b.1.1
    · simp [candidateNeighbor, he] at h
    · exact ⟨hb, fun e => he (congrArg (fun z : Lift => z.1.1) e.symm), (findUpperEdge_verified sites a b hb he).2.2.mp (by
        simpa only [candidateNeighbor, ite_eq_right he] using h)⟩
  · rintro ⟨hb, hn, hEdge⟩
    have he : a.1.1 ≠ b.1.1 := fun he => hn (hX hb ha he.symm)
    exact ⟨hb, by simpa only [candidateNeighbor, ite_eq_right he] using (findUpperEdge_verified sites a b hb he).2.2.mpr hEdge⟩

private def directRow (sites : List Lift) (w : Write) : Counted (Option UpperWriteRow) :=
  let witness := findStrictUpperSite sites w.lift
  match witness.out with
  | none => ⟨none, witness.steps + 12⟩
  | some q =>
    let neighbors := directNeighbors sites w.lift
    ⟨some ⟨w, q, neighbors.out⟩, witness.steps + neighbors.steps + 16⟩

private theorem directRow_out (sites : List Lift) (w : Write) :
    (directRow sites w).out = (findStrictUpperSite sites w.lift).out.map (fun q => ⟨w, q, (directNeighbors sites w.lift).out⟩) := by
  cases h : (findStrictUpperSite sites w.lift).out <;> simp [directRow, h]

private def directRows (sites : List Lift) : List Write → Counted (List UpperWriteRow)
  | [] => ⟨[], 4⟩
  | w :: ws =>
    let head := directRow sites w
    let rest := directRows sites ws
    ⟨head.out.toList ++ rest.out, head.steps + rest.steps + 8⟩

private theorem directRows_out (sites : List Lift) (ws : List Write) :
    (directRows sites ws).out = ws.filterMap fun w => (directRow sites w).out := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases h : (directRow sites w).out <;> simp [directRows, ih, h]

private theorem sitesSet_eq (ws : List Write) : {w | w ∈ ws.map Write.lift} = liftedSites ws := by
  ext w
  exact List.mem_map

def buildDirectUpperHull (ws : List Write) (ordered : OrderedSiteList ws) : Counted (UpperHullOutput ws) := by
  let sites := ws.map Write.lift
  let result := directRows sites ws
  have hSet : {w | w ∈ sites} = liftedSites ws := sitesSet_eq ws
  have hX : Set.InjOn (fun z : Lift => z.1.1) {w | w ∈ sites} := hSet.symm ▸ ordered.geometry.distinctX
  have hRows (row : UpperWriteRow) (hr : row ∈ result.out) :
      row.site ∈ ws ∧ (findStrictUpperSite sites row.site.lift).out = some row.strictQuery ∧
        row.neighbors = (directNeighbors sites row.site.lift).out := by
    change row ∈ (directRows sites ws).out at hr
    rw [directRows_out] at hr
    obtain ⟨w, hw, hRow⟩ := List.mem_filterMap.mp hr
    rw [directRow_out] at hRow
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hRow
    exact ⟨hw, hq, rfl⟩
  have hNo : sites.Nodup := by
    change (ws.map Write.lift).Nodup
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact ordered.sorted.imp fun h he => h.ne (congrArg (fun z : Lift => z.1.1) he)
  refine ⟨{
    rows := result.out
    fromInput := fun row hr => (hRows row hr).1
    strict := ?_
    completeSites := ?_
    distinctRows := ?_
    neighborsNodup := ?_
    neighborsExact := ?_
  }, result.steps + 10 * ws.length + 8⟩
  · intro row hr
    rw [← hSet]
    exact (findStrictUpperSite_verified sites row.site.lift (List.mem_map_of_mem (hRows row hr).1) hX).2.1 _ (hRows row hr).2.1
  · rintro _ ⟨w, hw, rfl⟩ ⟨q, hq⟩
    rw [← hSet] at hq
    have hGood := (findStrictUpperSite_verified sites w.lift (List.mem_map_of_mem hw) hX).2.2.mpr ⟨q, hq⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hGood
    refine ⟨⟨w, r, (directNeighbors sites w.lift).out⟩, ?_, rfl⟩
    change _ ∈ (directRows sites ws).out
    rw [directRows_out]
    exact List.mem_filterMap.mpr ⟨w, hw, by simp only [directRow_out, hr, Option.map_some]⟩
  · change (directRows sites ws).out.Pairwise _
    rw [directRows_out, List.pairwise_filterMap]
    apply ordered.sorted.imp
    intro u v huv a ha b hb
    have hOwner (w : Write) (r : UpperWriteRow) (he : (directRow sites w).out = some r) : r.site = w := by
      rw [directRow_out] at he
      obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp he
      rfl
    rw [hOwner u a ha, hOwner v b hb]
    exact fun he => huv.ne (congrArg Prod.fst he)
  · intro row hr
    rw [(hRows row hr).2.2]
    exact hNo.filter _
  · intro row hr z
    rw [(hRows row hr).2.2, directNeighbors_exact sites row.site.lift z (List.mem_map_of_mem (hRows row hr).1) hX]
    change (z ∈ {w | w ∈ sites} ∧ _) ↔ _
    rw [hSet]

private theorem directRow_steps (sites : List Lift) (w : Write) (hw : w.lift ∈ sites)
    (hX : Set.InjOn (fun z : Lift => z.1.1) {w | w ∈ sites}) :
    (directRow sites w).steps ≤ 110 * sites.length ^ 2 + 156 * sites.length + 100 := by
  have hWork := (findStrictUpperSite_verified sites w.lift hw hX).1
  have hNeighbors : (directNeighbors sites w.lift).steps = 66 * sites.length ^ 2 + 76 * sites.length + 4 := by
    simp only [directNeighbors]
    ring
  cases h : (findStrictUpperSite sites w.lift).out <;> simp only [directRow, h, hNeighbors] <;> omega

private theorem directRows_steps (sites : List Lift) (ws : List Write) (hW : ∀ w ∈ ws, w.lift ∈ sites)
    (hX : Set.InjOn (fun z : Lift => z.1.1) {w | w ∈ sites}) :
    (directRows sites ws).steps ≤ (110 * sites.length ^ 2 + 156 * sites.length + 108) * ws.length + 4 := by
  induction ws with
  | nil => simp [directRows]
  | cons w ws ih =>
    have hW' := directRow_steps sites w (hW w List.mem_cons_self) hX
    have hRest := ih fun z hz => hW z (List.mem_cons_of_mem _ hz)
    simp only [directRows, List.length_cons, Nat.mul_succ]
    omega

theorem buildDirectUpperHull_steps (ws : List Write) (ordered : OrderedSiteList ws) :
    (buildDirectUpperHull ws ordered).steps ≤ 220 * (ws.length + 1) ^ 3 := by
  let sites := ws.map Write.lift
  have hX : Set.InjOn (fun z : Lift => z.1.1) {w | w ∈ sites} := (sitesSet_eq ws).symm ▸ ordered.geometry.distinctX
  have hSteps := directRows_steps sites ws (fun _ h => List.mem_map_of_mem h) hX
  change (directRows sites ws).steps + 10 * ws.length + 8 ≤ _
  have hSize : sites.length = ws.length := List.length_map _
  rw [hSize] at hSteps
  calc
    _ ≤ (110 * ws.length ^ 2 + 156 * ws.length + 108) * ws.length + 4 + 10 * ws.length + 8 := by omega
    _ ≤ _ := by
      have he : 220 * (ws.length + 1) ^ 3 =
          (110 * ws.length ^ 2 + 156 * ws.length + 108) * ws.length + 4 + 10 * ws.length + 8 +
          (110 * ws.length ^ 3 + 504 * ws.length ^ 2 + 542 * ws.length + 208) := by ring
      rw [he]
      exact Nat.le_add_right _ _

theorem orderUpperSites_ordered (ws : List Write) (good : UpperBucketSites ws) :
    OrderedSiteList (orderUpperSites ws).out := by
  obtain ⟨_, hSet, hOrder, _, _⟩ := orderUpperSites_verified ws good
  exact ⟨⟨hSet.symm ▸ good.distinctX, hSet.symm ▸ good.noncollinear⟩, hOrder⟩

def prepareDirectUpperHull (ws : List Write) (good : UpperBucketSites ws) : Counted (UpperHullOutput ws) :=
  let ordered := orderUpperSites ws
  let spec := orderUpperSites_verified ws good
  let hull := buildDirectUpperHull ordered.out (orderUpperSites_ordered ws good)
  ⟨hull.out.transportSites spec.1 spec.2.1, ordered.steps + hull.steps + 8⟩

theorem prepareDirectUpperHull_steps (ws : List Write) (good : UpperBucketSites ws) :
    (prepareDirectUpperHull ws good).steps ≤ 500 * (ws.length + 1) ^ 3 := by
  let n := ws.length
  let ordered := orderUpperSites ws
  let hull := buildDirectUpperHull ordered.out (orderUpperSites_ordered ws good)
  obtain ⟨_, _, _, hLen, hSort⟩ := orderUpperSites_verified ws good
  have hHull := (buildDirectUpperHull_steps ordered.out (orderUpperSites_ordered ws good)).trans
    (Nat.mul_le_mul_left 220 (Nat.pow_le_pow_left (Nat.succ_le_succ hLen) 3))
  have hLog : n.log2 + 2 ≤ 2 * (n + 1) := by have h := Nat.log2_le_self n; omega
  have hMax : max 1 n ≤ n + 1 := max_le (Nat.succ_pos _) (Nat.le_succ _)
  have hSquare : (n.log2 + 2) * max 1 n ≤ 2 * (n + 1) ^ 2 := by
    exact (Nat.mul_le_mul hLog hMax).trans_eq (by ring)
  have hGrow : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hSort' := hSort.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 124 (hSquare.trans (Nat.mul_le_mul_left 2 hGrow))) _)
  have hPos : 0 < (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
  change ordered.steps + hull.steps + 8 ≤ _
  change ordered.steps ≤ 124 * (2 * (n + 1) ^ 3) + 12 at hSort'
  change hull.steps ≤ 220 * (n + 1) ^ 3 at hHull
  change _ ≤ 500 * (n + 1) ^ 3
  omega

end
end ConvexLean.AreaBuckets
