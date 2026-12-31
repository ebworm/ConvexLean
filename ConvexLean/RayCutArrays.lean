import ConvexLean.RayDyadicReverse
import ConvexLean.CutHierarchyLookup

/-! Materialize the two crossing arrays from the emitted query records. -/

namespace ConvexLean.DyadicCuts

open OrderedGraph RaySearch RayLayout CutSchedule
open Cost (Counted)

private theorem min_neighbors_eq {V : Type*} [LinearOrder V] (G : OrderedGraph V)
    (cut : OrderedGraph.Cut V) {p v : V} : G.firstAcross cut p = (v : WithTop V) ↔
      v ∈ G.rightNeighbors cut p ∧ ∀ u ∈ G.rightNeighbors cut p, v ≤ u := by
  constructor
  · intro h
    refine ⟨Finset.mem_of_min h, fun u hu => WithTop.coe_le_coe.mp ?_⟩
    rw [← h]
    exact Finset.min_le hu
  · rintro ⟨hv, hMin⟩
    exact le_antisymm (Finset.min_le hv) (Finset.le_min (fun u hu => WithTop.coe_le_coe.mpr (hMin u hu)))

private theorem max_neighbors_eq {V : Type*} [LinearOrder V] (G : OrderedGraph V)
    (cut : OrderedGraph.Cut V) {p v : V} : G.lastAcross cut p = (v : WithBot V) ↔
      v ∈ G.leftNeighbors cut p ∧ ∀ u ∈ G.leftNeighbors cut p, u ≤ v := by
  constructor
  · intro h
    refine ⟨Finset.mem_of_max h, fun u hu => WithBot.coe_le_coe.mp ?_⟩
    rw [← h]
    exact Finset.le_max hu
  · rintro ⟨hv, hMax⟩
    exact le_antisymm (Finset.max_le (fun u hu => WithBot.coe_le_coe.mpr (hMax u hu))) (Finset.le_max hv)

theorem pad_firstAcross {n H : ℕ} (G : OrderedGraph (Fin n)) (i : CutIndex H) (p v : Fin n) :
    G.padNat.firstAcross (Offset.cut (base i) (side i)) p.val = (v.val : WithTop ℕ) ↔
      G.firstAcross (cut i) p = (v : WithTop (Fin n)) := by
  refine (min_neighbors_eq G.padNat (Offset.cut (base i) (side i)) (p := p.val) (v := v.val)).trans ?_
  refine Iff.trans ?_ (min_neighbors_eq G (cut i) (p := p) (v := v)).symm
  have hMember (q : Fin n) : q.val ∈ G.padNat.rightNeighbors (Offset.cut (base i) (side i)) p.val ↔
      q ∈ G.rightNeighbors (cut i) p := by
    rw [mem_rightNeighbors, mem_rightNeighbors, padded_right_iff, padNat_edge]
  constructor
  · rintro ⟨hv, hMin⟩
    exact ⟨(hMember v).mp hv, fun u hu => hMin u.val ((hMember u).mpr hu)⟩
  · rintro ⟨hv, hMin⟩
    refine ⟨(hMember v).mpr hv, ?_⟩
    intro u hu
    obtain ⟨_, hE⟩ := G.padNat.mem_rightNeighbors.mp hu
    obtain ⟨_, hBound, _⟩ := hE
    let w : Fin n := ⟨u, hBound⟩
    exact hMin w ((hMember w).mp hu)

theorem pad_lastAcross {n H : ℕ} (G : OrderedGraph (Fin n)) (i : CutIndex H) (p v : Fin n) :
    G.padNat.lastAcross (Offset.cut (base i) (side i)) p.val = (v.val : WithBot ℕ) ↔
      G.lastAcross (cut i) p = (v : WithBot (Fin n)) := by
  refine (max_neighbors_eq G.padNat (Offset.cut (base i) (side i)) (p := p.val) (v := v.val)).trans ?_
  refine Iff.trans ?_ (max_neighbors_eq G (cut i) (p := p) (v := v)).symm
  have hMember (q : Fin n) : q.val ∈ G.padNat.leftNeighbors (Offset.cut (base i) (side i)) p.val ↔
      q ∈ G.leftNeighbors (cut i) p := by
    rw [mem_leftNeighbors, mem_leftNeighbors, padded_left_iff, padNat_edge]
  constructor
  · rintro ⟨hv, hMax⟩
    exact ⟨(hMember v).mp hv, fun u hu => hMax u.val ((hMember u).mpr hu)⟩
  · rintro ⟨hv, hMax⟩
    refine ⟨(hMember v).mpr hv, ?_⟩
    intro u hu
    obtain ⟨_, hE⟩ := G.padNat.mem_leftNeighbors.mp hu
    obtain ⟨hBound, _, _⟩ := hE
    let w : Fin n := ⟨u, hBound⟩
    exact hMax w ((hMember w).mp hu)

def recordTable (width : ℕ) (records : List (ℕ × ℕ)) : Counted (Array (Option ℕ)) :=
  let sorted := bucket width Prod.fst records
  ⟨Array.ofFn (fun i : Fin width => ((sorted.out.getD i.val []).head?).map Prod.snd),
    sorted.steps + 12 * width + 4⟩

theorem recordTable_steps (width : ℕ) (records : List (ℕ × ℕ)) :
    (recordTable width records).steps = 12 * records.length + 16 * width + 8 := by
  simp only [recordTable, bucket, scatter_steps]
  omega

theorem recordTable_size (width : ℕ) (records : List (ℕ × ℕ)) :
    (recordTable width records).out.size = width := by simp [recordTable]

theorem recordTable_get (width : ℕ) (records : List (ℕ × ℕ))
    (hUnique : ∀ {x y z}, (x, y) ∈ records → (x, z) ∈ records → y = z)
    {x y : ℕ} (hx : x < width) : (recordTable width records).out.getD x none = some y ↔ (x, y) ∈ records := by
  let rowsArray := Array.ofFn (fun i : Fin width => (((bucket width Prod.fst records).out.getD i.val []).head?).map Prod.snd)
  have hx' : x < rowsArray.size := by simpa [rowsArray] using hx
  change rowsArray.getD x none = some y ↔ _
  rw [← Array.getElem_eq_getD (h := hx') none]
  simp only [rowsArray, Array.getElem_ofFn, bucket_get _ _ _ hx]
  let rows := records.filter (fun e => decide (e.1 = x))
  change rows.head?.map Prod.snd = some y ↔ _
  cases hRows : rows with
  | nil =>
    simp only [List.head?_nil, Option.map_none, reduceCtorEq, false_iff]
    intro he
    have : (x, y) ∈ rows := List.mem_filter.mpr ⟨he, by simp⟩
    rw [hRows] at this
    exact List.not_mem_nil this
  | cons e es =>
    have hE : e ∈ rows := hRows.symm ▸ List.mem_cons_self
    obtain ⟨he, hKey⟩ := List.mem_filter.mp hE
    obtain ⟨a, b⟩ := e
    have hab : a = x := of_decide_eq_true hKey
    subst a
    simp only [List.head?_cons, Option.map_some, Option.some.injEq]
    exact ⟨fun h => h ▸ he, fun hy => hUnique he hy⟩

def localRecords {n : ℕ} (source target : ℕ) (rows : List (Fin n × Fin n)) : List (ℕ × ℕ) :=
  rows.map fun (p, v) => (p.val - source, v.val - target)

theorem localRecords_mem {n : ℕ} (source target : ℕ) (rows : List (Fin n × Fin n))
    (hLower : ∀ p v, (p, v) ∈ rows → source ≤ p.val ∧ target ≤ v.val) {x y : ℕ} :
    (x, y) ∈ localRecords source target rows ↔
      ∃ p v, (p, v) ∈ rows ∧ p.val = source + x ∧ v.val = target + y := by
  constructor
  · intro hm
    obtain ⟨⟨p, v⟩, hRow, hEq⟩ := List.mem_map.mp hm
    obtain ⟨hP, hV⟩ := Prod.mk.inj hEq
    obtain ⟨hL, hR⟩ := hLower p v hRow
    exact ⟨p, v, hRow, by omega, by omega⟩
  · rintro ⟨p, v, hmem, hP, hV⟩
    exact List.mem_map.mpr ⟨(p, v), hmem, Prod.ext (by change p.val - source = x; omega)
      (by change v.val - target = y; omega)⟩

noncomputable def crossingArrays {n H : ℕ} {T : Terrain (Fin n)} (i : CutIndex H)
    (fDir : RayPreprocess.Directory T (padded (atSlot n) (base i + side i) i.1.val))
    (gDir : RayPreprocess.Directory T.reverse (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val)) :
    Counted Arrays :=
  let f := forwardCut i fDir
  let g := backwardCut i gDir
  let forward := recordTable (side i) (localRecords (base i) (base i + side i) f.out)
  let backward := recordTable (side i) (localRecords (base i + side i) (base i) (g.out.map fun a => (OrderDual.ofDual a.1, OrderDual.ofDual a.2)))
  ⟨⟨side i, forward.out, backward.out, #[], #[], #[], #[]⟩,
    f.steps + g.steps + forward.steps + backward.steps + 12 * f.out.length + 12 * g.out.length + 16⟩

theorem crossingArrays_lastSize {n H : ℕ} {T : Terrain (Fin n)} (i : CutIndex H)
    (fDir : RayPreprocess.Directory T (padded (atSlot n) (base i + side i) i.1.val))
    (gDir : RayPreprocess.Directory T.reverse (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val)) :
    (crossingArrays i fDir gDir).out.lastAcross.size = side i := by
  unfold crossingArrays
  exact recordTable_size _ _

theorem crossingArrays_spec {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped) (i : CutIndex H)
    (fDir : RayPreprocess.Directory T (padded (atSlot n) (base i + side i) i.1.val))
    (gDir : RayPreprocess.Directory T.reverse (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val)) :
    Inside.Crossing T.visibilityGraph.padNat (base i) (crossingArrays i fDir gDir).out := by
  classical
  let F := (forwardCut i fDir).out
  let B := (backwardCut i gDir).out.map fun a => (OrderDual.ofDual a.1, OrderDual.ofDual a.2)
  have hF (p v : Fin n) : (p, v) ∈ F ↔ p ∈ (cut i).left ∧
      T.visibilityGraph.firstAcross (cut i) p = (v : WithTop (Fin n)) := forwardCut_verified hX i fDir
  have hB (p v : Fin n) : (p, v) ∈ B ↔ p ∈ (cut i).right ∧
      T.visibilityGraph.lastAcross (cut i) p = (v : WithBot (Fin n)) := by
    rw [← backwardCut_verified hX i gDir]
    constructor
    · intro hm
      obtain ⟨⟨a, b⟩, hMem, hEq⟩ := List.mem_map.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact hMem
    · intro hm
      exact List.mem_map.mpr ⟨_, hm, rfl⟩
  let fRows := localRecords (base i) (base i + side i) F
  let bRows := localRecords (base i + side i) (base i) B
  have hLocalF {x y : ℕ} : (x, y) ∈ fRows ↔ ∃ p v, (p, v) ∈ F ∧ p.val = base i + x ∧ v.val = base i + side i + y :=
    localRecords_mem _ _ _ (fun p v hRow =>
      ⟨((left_bounds i p).mp ((hF p v).mp hRow).1).1,
        ((right_bounds i v).mp (T.visibilityGraph.firstAcross_mem ((hF p v).mp hRow).2).1).1⟩)
  have hLocalB {x y : ℕ} : (y, x) ∈ bRows ↔ ∃ p v, (p, v) ∈ B ∧ p.val = base i + side i + y ∧ v.val = base i + x :=
    localRecords_mem _ _ _ (fun p v hRow =>
      ⟨((right_bounds i p).mp ((hB p v).mp hRow).1).1,
        ((left_bounds i v).mp (T.visibilityGraph.lastAcross_mem ((hB p v).mp hRow).2).1).1⟩)
  have hFunF {x y z : ℕ} (hy : (x, y) ∈ fRows) (hz : (x, z) ∈ fRows) : y = z := by
    obtain ⟨p, v, hv, hp, hvE⟩ := hLocalF.mp hy
    obtain ⟨q, w, hw, hq, hwE⟩ := hLocalF.mp hz
    have he : p = q := Fin.ext (hp.trans hq.symm)
    subst q
    have hvw : v = w := WithTop.coe_injective (((hF p v).mp hv).2.symm.trans ((hF p w).mp hw).2)
    subst w
    omega
  have hFunB {x y z : ℕ} (hy : (x, y) ∈ bRows) (hz : (x, z) ∈ bRows) : y = z := by
    obtain ⟨p, v, hv, hp, hvE⟩ := hLocalB.mp hy
    obtain ⟨q, w, hw, hq, hwE⟩ := hLocalB.mp hz
    have he : p = q := Fin.ext (hp.trans hq.symm)
    subst q
    have hvw : v = w := WithBot.coe_injective (((hB p v).mp hv).2.symm.trans ((hB p w).mp hw).2)
    subst w
    omega
  let G := T.visibilityGraph.padNat
  let C := Offset.cut (base i) (side i)
  constructor
  · intro x y hx hy
    change x < side i at hx
    change y < side i at hy
    change (recordTable (side i) fRows).out.getD x none = some y ↔ G.firstAcross C (base i+x) = (base i+side i+y : ℕ)
    rw [recordTable_get _ _ hFunF hx, hLocalF]
    constructor
    · rintro ⟨p, v, hm, hp, hv⟩
      rw [← hp, ← hv]
      exact (pad_firstAcross T.visibilityGraph i p v).mpr ((hF p v).mp hm).2
    · intro he
      obtain ⟨_, hP, hV, _⟩ := G.firstAcross_mem he
      let p : Fin n := ⟨base i+x, hP⟩
      let v : Fin n := ⟨base i+side i+y, hV⟩
      exact ⟨p, v, (hF p v).mpr ⟨(left_bounds i p).mpr ⟨Nat.le_add_right _ _, by dsimp [p]; omega⟩,
        (pad_firstAcross T.visibilityGraph i p v).mp he⟩, rfl, rfl⟩
  · intro x y hx hy
    change x < side i at hx
    change y < side i at hy
    change (recordTable (side i) bRows).out.getD y none = some x ↔ G.lastAcross C (base i+side i+y) = (base i+x : ℕ)
    rw [recordTable_get _ _ hFunB hy, hLocalB]
    constructor
    · rintro ⟨p, v, hm, hp, hv⟩
      rw [← hp, ← hv]
      exact (pad_lastAcross T.visibilityGraph i p v).mpr ((hB p v).mp hm).2
    · intro he
      obtain ⟨_, hV, hP, _⟩ := G.lastAcross_mem he
      let p : Fin n := ⟨base i+side i+y, hP⟩
      let v : Fin n := ⟨base i+x, hV⟩
      exact ⟨p, v, (hB p v).mpr ⟨(right_bounds i p).mpr ⟨Nat.le_add_right _ _, by dsimp [p]; omega⟩,
        (pad_lastAcross T.visibilityGraph i p v).mp he⟩, rfl, rfl⟩
  · intro x y hx he
    change x < side i at hx
    change y < side i
    change (recordTable (side i) fRows).out.getD x none = some y at he
    obtain ⟨p, v, hm, _, hv⟩ := hLocalF.mp ((recordTable_get _ _ hFunF hx).mp he)
    have h := ((right_bounds i v).mp (T.visibilityGraph.firstAcross_mem ((hF p v).mp hm).2).1).2
    omega
  · intro x y hy he
    change y < side i at hy
    change x < side i
    change (recordTable (side i) bRows).out.getD y none = some x at he
    obtain ⟨p, v, hm, _, hv⟩ := hLocalB.mp ((recordTable_get _ _ hFunB hy).mp he)
    have h := ((left_bounds i v).mp (T.visibilityGraph.lastAcross_mem ((hB p v).mp hm).2).1).2
    omega

end ConvexLean.DyadicCuts
