import ConvexLean.QuadCount
import ConvexLean.HigherStopBridge
import ConvexLean.VisibleHierarchy
import ConvexLean.CutDAGAdapter
import ConvexLean.TerrainLookup
import Mathlib.Data.Fin.Rev

/-! Conversion of whole-side and nearest-higher ranges to the predecessor
queries of the measured visibility hierarchy. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Projection (GeneralPosition RightVertex Visible terrainPoint)
open CutDAGAdapter (terrainIndex rankedTerrain rankedTerrain_capped terrainIndex_lt)
open OrderedGraph
open scoped Classical

variable {n m : Nat}

def reverseRanks (G : OrderedGraph (Fin m)) : OrderedGraph (Fin m) :=
  ⟨fun a b => G.edge b.rev a.rev, fun h => Fin.rev_lt_rev.mp (G.edge_lt h)⟩

theorem reverseRanks_capped (G : OrderedGraph (Fin m)) (h : G.Capped) : (reverseRanks G).Capped := by
  intro a b c d hab hbc hcd hac hbd
  exact h (Fin.rev_lt_rev.mpr hcd) (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab) hbd hac

def lowerRank (query : Fin m) (stop : Option (Fin m)) : Fin m :=
  match stop with
  | none => ⟨0, (Nat.zero_le query.val).trans_lt query.isLt⟩
  | some s => if h : s.val + 1 < m then ⟨s.val + 1, h⟩ else query

theorem lowerRank_le_iff {u v : Fin m} (hu : u < v) (stop : Option (Fin m)) :
    lowerRank v stop ≤ u ↔ (match stop with | none => True | some s => s < u) := by
  cases stop with
  | none =>
    change 0 ≤ u.val ↔ True
    simp
  | some s =>
    by_cases h : s.val + 1 < m
    · rw [lowerRank, dite_eq_left h]
      change s.val + 1 ≤ u.val ↔ s.val < u.val
      omega
    · rw [lowerRank, dite_eq_right h]
      change v.val ≤ u.val ↔ s.val < u.val
      change u.val < v.val at hu
      omega

theorem predecessor_range_card (G : OrderedGraph (Fin m)) (y : Fin m) (stop : Option (Fin m)) :
    (G.visiblePredecessors (lowerRank y stop) y).card =
      (Finset.univ.filter fun x => G.edge x y ∧ (match stop with | none => True | some s => s < x)).card := by
  apply congrArg Finset.card
  ext x
  simp only [visiblePredecessors, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm.trans (and_congr_right fun h => lowerRank_le_iff (G.edge_lt h) stop)

private theorem card_image_filter {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : A → Prop) [DecidablePred f] (g : B → Prop) [DecidablePred g] (h : ∀ a, f a ↔ g (e a)) :
    (Finset.univ.filter f).card = (Finset.univ.filter g).card := by
  have he : (Finset.univ.filter f).image e = Finset.univ.filter g := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (h a).mp ha
    · intro hb
      exact ⟨e.symm b, (h _).mpr (by simpa using hb), e.apply_symm_apply b⟩
  rw [← he, Finset.card_image_of_injective _ e.injective]

theorem ranked_predecessors_card (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (y : Fin (Nat.card (RightVertex P p))) (stop : Option (Fin (Nat.card (RightVertex P p)))) :
    ((rankedTerrain P p hGP).visiblePredecessors (lowerRank y stop) y).card =
      (Finset.univ.filter fun z : RightVertex P p => Visible P p z (terrainIndex P p hGP y) ∧
        (match stop with
        | none => True
        | some s => (terrainPoint P p (terrainIndex P p hGP s)).1 < (terrainPoint P p z).1)).card := by
  rw [predecessor_range_card]
  apply card_image_filter (terrainIndex P p hGP).toEquiv
  intro a
  apply and_congr_right
  intro _
  cases stop with
  | none => rfl
  | some s => exact (terrainIndex_lt P p hGP).symm

theorem ranked_successors_card (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (y : Fin (Nat.card (RightVertex P p))) (stop : Option (Fin (Nat.card (RightVertex P p)))) :
    ((reverseRanks (rankedTerrain P p hGP)).visiblePredecessors (lowerRank y.rev (stop.map Fin.rev)) y.rev).card =
      (Finset.univ.filter fun z : RightVertex P p => Visible P p (terrainIndex P p hGP y) z ∧
        (match stop with
        | none => True
        | some s => (terrainPoint P p z).1 < (terrainPoint P p (terrainIndex P p hGP s)).1)).card := by
  rw [predecessor_range_card]
  apply card_image_filter (Fin.revPerm.trans (terrainIndex P p hGP).toEquiv)
  intro a
  have he : (Fin.revPerm.trans (terrainIndex P p hGP).toEquiv) a = terrainIndex P p hGP a.rev := rfl
  rw [he]
  simp only [reverseRanks, rankedTerrain, Fin.rev_rev]
  apply and_congr_right
  intro _
  cases stop with
  | none => rfl
  | some s => exact Fin.rev_lt_iff.trans (terrainIndex_lt P p hGP).symm

open Cost (Counted)
open CutSchedule (Arrays)
open DyadicCuts (CutIndex base side)

structure VisibilityCuts {m : Nat} (G : OrderedGraph (Fin m)) where
  height : Nat
  tables : CutIndex height → Arrays
  padded : m ≤ 2 ^ height
  sideSize : ∀ i, (tables i).side = side i
  models : ∀ i, CutSchedule.Offset.Models G.padNat (base i) (tables i)
  bounded : ∀ i y x, y < (tables i).side → (tables i).g y = some x → x < (tables i).side

def runRankedRows (G : OrderedGraph (Fin m)) (forward : VisibilityCuts G)
    (backward : VisibilityCuts (reverseRanks G)) (previous next : Fin m → Option (Fin m)) :
    Counted (Array Nat × Array Nat) :=
  let incoming := CutSchedule.VisibleHierarchy.run forward.tables (fun y => lowerRank y (previous y))
  let outgoing := CutSchedule.VisibleHierarchy.run backward.tables
    (fun y => lowerRank y ((next y.rev).map Fin.rev))
  ⟨(outgoing.out, incoming.out), outgoing.steps + incoming.steps + 4⟩

private abbrev TerrainSize (P : Input n) (p : Fin n) := Nat.card (RightVertex P p)

theorem runRankedRows_spec (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (forward : VisibilityCuts (rankedTerrain P p hGP))
    (backward : VisibilityCuts (reverseRanks (rankedTerrain P p hGP)))
    (previous next : Fin (TerrainSize P p) → Option (Fin (TerrainSize P p)))
    (y : Fin (TerrainSize P p)) :
    let out := (runRankedRows (rankedTerrain P p hGP) forward backward previous next).out
    out.1.getD y.rev.val 0 = (Finset.univ.filter fun z : RightVertex P p =>
      Visible P p (terrainIndex P p hGP y) z ∧
        (match next y with
        | none => True
        | some s => (terrainPoint P p z).1 < (terrainPoint P p (terrainIndex P p hGP s)).1)).card ∧
    out.2.getD y.val 0 = (Finset.univ.filter fun z : RightVertex P p =>
      Visible P p z (terrainIndex P p hGP y) ∧
        (match previous y with
        | none => True
        | some s => (terrainPoint P p (terrainIndex P p hGP s)).1 < (terrainPoint P p z).1)).card := by
  dsimp only [runRankedRows]
  let hX := rankedTerrain_capped P p hGP
  constructor
  · rw [CutSchedule.VisibleHierarchy.run_verified _ (reverseRanks_capped _ hX) backward.padded
      backward.tables backward.sideSize backward.models backward.bounded, Fin.rev_rev]
    exact ranked_successors_card P p hGP y (next y)
  · rw [CutSchedule.VisibleHierarchy.run_verified _ hX forward.padded forward.tables forward.sideSize
      forward.models forward.bounded]
    exact ranked_predecessors_card P p hGP y (previous y)

theorem runRankedRows_full (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (forward : VisibilityCuts (rankedTerrain P p hGP))
    (backward : VisibilityCuts (reverseRanks (rankedTerrain P p hGP)))
    (y : Fin (TerrainSize P p)) :
    let out := (runRankedRows (rankedTerrain P p hGP) forward backward (fun _ => none) (fun _ => none)).out
    (out.1.getD y.rev.val 0, out.2.getD y.val 0) =
      ((fullNeighbors P (terrainIndex P p hGP y) true).card,
        (fullNeighbors P (terrainIndex P p hGP y) false).card) := by
  have h := runRankedRows_spec P p hGP forward backward (fun _ => none) (fun _ => none) y
  apply Prod.ext
  · simpa [fullNeighbors] using h.1
  · simpa [fullNeighbors] using h.2

structure RankStops {p : Fin n} (Q : Input n) (hGP : GeneralPosition Q) where
  previous : Fin (TerrainSize Q p) → Option (Fin (TerrainSize Q p))
  next : Fin (TerrainSize Q p) → Option (Fin (TerrainSize Q p))
  left (y : Fin (TerrainSize Q p)) (z : RightVertex Q p) :
    (match previous y with
    | none => True
    | some s => (terrainPoint Q p (terrainIndex Q p hGP s)).1 < (terrainPoint Q p z).1) ↔
      afterPrevHigher hGP (terrainIndex Q p hGP y) z
  right (y : Fin (TerrainSize Q p)) (z : RightVertex Q p) :
    (match next y with
    | none => True
    | some s => (terrainPoint Q p z).1 < (terrainPoint Q p (terrainIndex Q p hGP s)).1) ↔
      beforeNextHigher hGP (terrainIndex Q p hGP y) z

open Projection (terrainOrder projectedTerrain)

private def nextHigherValue {Q : Input n} {p : Fin n} (hGP : GeneralPosition Q)
    (y : RightVertex Q p) : WithTop (RightVertex Q p) :=
  @RaySearch.Terrain.firstHigher _ (terrainOrder Q p hGP) inferInstance (projectedTerrain Q p hGP) y

private def prevHigherValue {Q : Input n} {p : Fin n} (hGP : GeneralPosition Q)
    (y : RightVertex Q p) : WithTop (OrderDual (RightVertex Q p)) :=
  let order := terrainOrder Q p hGP
  let reverseOrder := @OrderDual.instLinearOrder (RightVertex Q p) order
  @RaySearch.Terrain.firstHigher _ reverseOrder inferInstance
    (@RaySearch.Terrain.reverse _ order (projectedTerrain Q p hGP)) (OrderDual.toDual y)

def PrevStopsValid (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (previous : Fin (TerrainSize Q p) → Option (Fin (TerrainSize Q p))) : Prop :=
  ∀ y, HigherStack.stopValue (((previous y).map fun s => OrderDual.toDual (terrainIndex Q p hGP s))) =
    prevHigherValue hGP (terrainIndex Q p hGP y)

def NextStopsValid (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (next : Fin (TerrainSize Q p) → Option (Fin (TerrainSize Q p))) : Prop :=
  ∀ y, HigherStack.stopValue (((next y).map fun s => terrainIndex Q p hGP s)) =
    nextHigherValue hGP (terrainIndex Q p hGP y)

def rankStopsOfBlockers {Q : Input n} {p : Fin n} {hGP : GeneralPosition Q}
    {previous next : Fin (TerrainSize Q p) → Option (Fin (TerrainSize Q p))}
    (hPrev : PrevStopsValid Q p hGP previous) (hNext : NextStopsValid Q p hGP next) : RankStops (p := p) Q hGP where
  previous := previous
  next := next
  left y z := by
    have he := hPrev y
    dsimp only [prevHigherValue] at he
    dsimp only [afterPrevHigher]
    rw [← he]
    cases h : previous y with
    | none => simp [HigherStack.stopValue]
    | some s =>
      simp only [Option.map_some, HigherStack.stopValue, WithTop.coe_lt_coe]
      rfl
  right y z := by
    have he := hNext y
    unfold nextHigherValue at he
    unfold beforeNextHigher
    rw [← he]
    cases h : next y with
    | none => simp [HigherStack.stopValue]
    | some s =>
      simp only [Option.map_some, HigherStack.stopValue, WithTop.coe_lt_coe]
      rfl

theorem runRankedRows_bounded (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (forward : VisibilityCuts (rankedTerrain (reflectX P) p (reflectX_generalPosition P hGP)))
    (backward : VisibilityCuts (reverseRanks (rankedTerrain (reflectX P) p (reflectX_generalPosition P hGP))))
    (stops : RankStops (p := p) (reflectX P) (reflectX_generalPosition P hGP))
    (y : Fin (TerrainSize (reflectX P) p)) :
    let hGP' := reflectX_generalPosition P hGP
    let q := terrainIndex (reflectX P) p hGP' y
    let G := rankedTerrain (reflectX P) p hGP'
    let out := (runRankedRows G forward backward stops.previous stops.next).out
    (out.1.getD y.rev.val 0, out.2.getD y.val 0) =
      ((boundedNeighbors P hGP q true).card, (boundedNeighbors P hGP q false).card) := by
  dsimp only
  have h := runRankedRows_spec _ p _ forward backward stops.previous stops.next y
  apply Prod.ext
  · rw [h.1]
    dsimp only
    apply congrArg Finset.card
    ext z
    simp only [boundedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, ite_true]
    apply and_congr_right
    intro _
    have hz := stops.right y z
    cases hStop : stops.next y <;> simpa only [hStop] using hz
  · rw [h.2]
    dsimp only
    apply congrArg Finset.card
    ext z
    simp only [boundedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ite_false]
    apply and_congr_right
    intro _
    have hz := stops.left y z
    cases hStop : stops.previous y <;> simpa only [hStop] using hz

private theorem hierarchyGather_size {m H : Nat} (tables : CutIndex H → Arrays) (first : Fin m → Fin m)
    (cuts : List (CutIndex H)) (rows : Array Nat) :
    (CutSchedule.VisibleHierarchy.gather tables first cuts rows).out.size = rows.size := by
  induction cuts generalizing rows with
  | nil => rfl
  | cons i is ih =>
    simp [CutSchedule.VisibleHierarchy.gather, ih, CutSchedule.VisibleHierarchy.addRows_size]

private theorem hierarchyRun_size {m H : Nat} (tables : CutIndex H → Arrays) (first : Fin m → Fin m) :
    (CutSchedule.VisibleHierarchy.run tables first).out.size = m := by
  simp [CutSchedule.VisibleHierarchy.run, hierarchyGather_size]

theorem runRankedRows_outgoing_size (G : OrderedGraph (Fin m)) (forward : VisibilityCuts G)
    (backward : VisibilityCuts (reverseRanks G)) (previous next : Fin m → Option (Fin m)) :
    (runRankedRows G forward backward previous next).out.1.size = m := by
  simp [runRankedRows, hierarchyRun_size]

def unpackRankedRows (P : Input n) (p : Fin n) (counts : Array Nat × Array Nat) :
    Counted (Vector (Nat × Nat) n) :=
  let ranks := Projection.rankLookup P p
  let row := Vector.ofFn fun i : Fin n =>
    let y := ranks.out.getD i.val 0
    (counts.1.getD (counts.1.size - 1 - y) 0, counts.2.getD y 0)
  ⟨row, ranks.steps + 20 * n + 4⟩

theorem unpackRankedRows_get (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (counts : Array Nat × Array Nat) (hSize : counts.1.size = TerrainSize P p)
    (y : Fin (TerrainSize P p)) :
    (unpackRankedRows P p counts).out.get (terrainIndex P p hGP y).val =
      (counts.1.getD y.rev.val 0, counts.2.getD y.val 0) := by
  have hGet {A : Type} (f : Fin n → A) (i : Fin n) : (Vector.ofFn f).get i = f i := by
    change (Vector.ofFn f)[i.val]'i.isLt = _
    rw [Vector.getElem_ofFn]
  simp only [unpackRankedRows, hGet, Projection.rankLookup_get P p hGP, hSize]
  congr 2
  rw [Fin.val_rev]
  omega

def assembleFullRow (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (forward : Counted (VisibilityCuts (rankedTerrain P p hGP)))
    (backward : Counted (VisibilityCuts (reverseRanks (rankedTerrain P p hGP)))) :
    Counted (Vector (Nat × Nat) n) :=
  let ranked := runRankedRows (rankedTerrain P p hGP) forward.out backward.out (fun _ => none) (fun _ => none)
  let row := unpackRankedRows P p ranked.out
  ⟨row.out, forward.steps + backward.steps + ranked.steps + row.steps + 4⟩

theorem assembleFullRow_get (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (forward : Counted (VisibilityCuts (rankedTerrain P p hGP)))
    (backward : Counted (VisibilityCuts (reverseRanks (rankedTerrain P p hGP)))) (z : RightVertex P p) :
    (assembleFullRow P p hGP forward backward).out.get z.val =
      ((fullNeighbors P z true).card, (fullNeighbors P z false).card) := by
  let e := (terrainIndex P p hGP).toEquiv
  let y := e.symm z
  have he : terrainIndex P p hGP y = z := e.apply_symm_apply z
  rw [← he]
  unfold assembleFullRow
  rw [unpackRankedRows_get P p hGP _ (runRankedRows_outgoing_size _ _ _ _ _) y]
  exact runRankedRows_full P p hGP forward.out backward.out y

def assembleBoundedRow (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (forward : Counted (VisibilityCuts (rankedTerrain (reflectX P) p (reflectX_generalPosition P hGP))))
    (backward : Counted (VisibilityCuts (reverseRanks (rankedTerrain (reflectX P) p (reflectX_generalPosition P hGP)))))
    (stops : Counted (RankStops (p := p) (reflectX P) (reflectX_generalPosition P hGP))) :
    Counted (Vector (Nat × Nat) n) :=
  let G := rankedTerrain (reflectX P) p (reflectX_generalPosition P hGP)
  let ranked := runRankedRows G forward.out backward.out stops.out.previous stops.out.next
  let row := unpackRankedRows (reflectX P) p ranked.out
  ⟨row.out, forward.steps + backward.steps + stops.steps + ranked.steps + row.steps + 4⟩

theorem assembleBoundedRow_get (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (forward : Counted (VisibilityCuts (rankedTerrain (reflectX P) p (reflectX_generalPosition P hGP))))
    (backward : Counted (VisibilityCuts (reverseRanks (rankedTerrain (reflectX P) p (reflectX_generalPosition P hGP)))))
    (stops : Counted (RankStops (p := p) (reflectX P) (reflectX_generalPosition P hGP)))
    (z : RightVertex (reflectX P) p) : (assembleBoundedRow P p hGP forward backward stops).out.get z.val =
      ((boundedNeighbors P hGP z true).card, (boundedNeighbors P hGP z false).card) := by
  let hGP' := reflectX_generalPosition P hGP
  let e := (terrainIndex (reflectX P) p hGP').toEquiv
  let y := e.symm z
  have he : terrainIndex (reflectX P) p hGP' y = z := e.apply_symm_apply z
  rw [← he]
  unfold assembleBoundedRow
  rw [unpackRankedRows_get (reflectX P) p hGP' _ (runRankedRows_outgoing_size _ _ _ _ _) y]
  exact runRankedRows_bounded P p hGP forward.out backward.out stops.out y

structure MeasuredCuts (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q) where
  forward : Counted (VisibilityCuts (rankedTerrain Q p hGP))
  reversed : Counted (VisibilityCuts (reverseRanks (rankedTerrain Q p hGP)))

private def collectRows (make : Fin n → Counted (Vector (Nat × Nat) n)) :
    List (Fin n) → Counted (List (Vector (Nat × Nat) n))
  | [] => ⟨[], 4⟩
  | p :: ps =>
    let here := make p
    let tail := collectRows make ps
    ⟨here.out :: tail.out, here.steps + tail.steps + 8⟩

private theorem collectRows_spec (make : Fin n → Counted (Vector (Nat × Nat) n)) (ps : List (Fin n)) :
    (collectRows make ps).out = ps.map (fun p => (make p).out) ∧
    (collectRows make ps).steps = (ps.map (fun p => (make p).steps)).sum + 8 * ps.length + 4 := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    simp only [collectRows, ih.1, ih.2, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    refine ⟨trivial, ?_⟩
    omega

private def packRows (make : Fin n → Counted (Vector (Nat × Nat) n)) : Counted (PartnerTable n) :=
  let rows := collectRows make (List.finRange n)
  ⟨⟨rows.out.toArray, by simp [rows, (collectRows_spec make _).1]⟩, rows.steps + 4 * n + 4⟩

private theorem packRows_get (make : Fin n → Counted (Vector (Nat × Nat) n)) (p : Fin n) :
    (packRows make).out.get p = (make p).out := by
  change ((collectRows make (List.finRange n)).out.toArray)[p.val]'_ = _
  simp [(collectRows_spec make _).1]

private theorem packRows_steps (make : Fin n → Counted (Vector (Nat × Nat) n)) :
    (packRows make).steps = ((List.finRange n).map (fun p => (make p).steps)).sum + 12 * n + 8 := by
  simp only [packRows, (collectRows_spec make _).2, List.length_finRange]
  omega

def assembleVisibilityTables (P : Input n) (hGP : GeneralPosition P)
    (full : ∀ p, MeasuredCuts P p hGP)
    (bounded : ∀ p, MeasuredCuts (reflectX P) p (reflectX_generalPosition P hGP))
    (stops : ∀ p, Counted (RankStops (p := p) (reflectX P) (reflectX_generalPosition P hGP))) :
    Counted (VisibilityTables n) :=
  let first := packRows (fun p => assembleFullRow P p hGP (full p).forward (full p).reversed)
  let second := packRows (fun p => assembleBoundedRow P p hGP (bounded p).forward (bounded p).reversed (stops p))
  ⟨⟨first.out, second.out⟩, first.steps + second.steps + 4⟩

theorem assembleVisibilityTables_models (P : Input n) (hGP : GeneralPosition P)
    (full : ∀ p, MeasuredCuts P p hGP)
    (bounded : ∀ p, MeasuredCuts (reflectX P) p (reflectX_generalPosition P hGP))
    (stops : ∀ p, Counted (RankStops (p := p) (reflectX P) (reflectX_generalPosition P hGP))) :
    (assembleVisibilityTables P hGP full bounded stops).out.Models P hGP := by
  constructor
  · intro a b hab
    simp only [assembleVisibilityTables, packRows_get]
    exact assembleFullRow_get P a hGP (full a).forward (full a).reversed ⟨b, hab⟩
  · intro a b hab
    simp only [assembleVisibilityTables, packRows_get]
    exact assembleBoundedRow_get P b hGP (bounded b).forward (bounded b).reversed (stops b)
      ⟨a, neg_lt_neg hab⟩

theorem assembleVisibilityTables_steps (P : Input n) (hGP : GeneralPosition P)
    (full : ∀ p, MeasuredCuts P p hGP)
    (bounded : ∀ p, MeasuredCuts (reflectX P) p (reflectX_generalPosition P hGP))
    (stops : ∀ p, Counted (RankStops (p := p) (reflectX P) (reflectX_generalPosition P hGP))) :
    (assembleVisibilityTables P hGP full bounded stops).steps =
      ((List.finRange n).map (fun p => (assembleFullRow P p hGP (full p).forward (full p).reversed).steps)).sum +
      ((List.finRange n).map (fun p => (assembleBoundedRow P p hGP (bounded p).forward (bounded p).reversed
        (stops p)).steps)).sum + 24 * n + 20 := by
  simp only [assembleVisibilityTables, packRows_steps]
  omega

theorem count_from_visibility_cuts_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (EmptyDagSolve.AnchorDAG (sheared P) p))
    (hU : ∀ p, (prepare p).out.Unambiguous)
    (full : ∀ p, MeasuredCuts (sheared P) p ((generalPosition_sheared_iff P).mpr hGP))
    (bounded : ∀ p, MeasuredCuts (reflectX (sheared P)) p
      (reflectX_generalPosition (sheared P) ((generalPosition_sheared_iff P).mpr hGP)))
    (stops : ∀ p, Counted (RankStops (p := p) (reflectX (sheared P))
      (reflectX_generalPosition (sheared P) ((generalPosition_sheared_iff P).mpr hGP)))) :
    let visibility := assembleVisibilityTables (sheared P) ((generalPosition_sheared_iff P).mpr hGP) full bounded stops
    (runFromVisibility P prepare visibility).out =
      ((convexCycles (sheared P)).card, (nonconvexCycles (sheared P)).card) := by
  exact runFromVisibility_correct P hGP prepare hU _ (assembleVisibilityTables_models _ _ full bounded stops)

end ConvexLean.EmptyQuadIncidence
