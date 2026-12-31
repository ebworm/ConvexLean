import ConvexLean.PolygonFanDAG
import ConvexLean.PolygonFanPrepare

/-! Assemble one retained clique graph from a complete report of visible edges. -/
namespace ConvexLean.PolygonVisibility.FanPrepare

open Cost (Counted)
open PathRepresentation AnchorUnion
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def buildPart (F : FanModel P R) (rep : Reports P R) (A : PreparedFans F rep)
    (hComplete : rep.Complete) (p : Fin n) (j : Bool) : Counted (PartGraphResult F p j) :=
  let ranked := rankedPartRun F rep A hComplete p j
  let built := partGraphResult F p j ranked.out
  ⟨built.out, ranked.steps + built.steps + 4⟩

variable (F : FanModel P R) (rep : Reports P R) (hComplete : rep.Complete)

abbrev PartTable (F : FanModel P R) :=
  Vector (Σ i : Fin (n * 2), Counted (PartGraphResult F (fanAddress n i).1 (fanAddress n i).2)) (n * 2)

def partTable (A : PreparedFans F rep) : PartTable F :=
  Vector.ofFn fun i => ⟨i, buildPart F rep A hComplete (fanAddress n i).1 (fanAddress n i).2⟩

def partAt (A : PreparedFans F rep) (table : PartTable F) (hTable : table = partTable F rep hComplete A)
    (p : Fin n) (j : Bool) : Counted (PartGraphResult F p j) := by
  let key := (fanAddress n).symm (p, j)
  let entry := table[key.val]'key.isLt
  have hEntry : fanAddress n entry.1 = (p, j) := by
    have he : entry.1 = key := by simp [entry, hTable, partTable]
    rw [he, Equiv.apply_symm_apply]
  exact cast (congrArg (fun ij : Fin n × Bool => Counted (PartGraphResult F ij.1 ij.2)) hEntry) entry.2

private theorem cast_readback {I K : Type*} {Q : K → Type*} (tag : I → K) (build : ∀ x, Q x)
    {entry : Σ i, Q (tag i)} {i : I} {key : K}
    (he : entry = ⟨i, build (tag i)⟩) (hKey : tag entry.1 = key) :
    cast (congrArg Q hKey) entry.2 = build key := by
  subst entry
  cases hKey
  rfl

theorem partAt_eq (A : PreparedFans F rep) (table : PartTable F) (hTable : table = partTable F rep hComplete A)
    (p : Fin n) (j : Bool) : partAt F rep hComplete A table hTable p j = buildPart F rep A hComplete p j := by
  subst table
  let key := (fanAddress n).symm (p, j)
  have hRead : (partTable F rep hComplete A)[key.val]'key.isLt =
      ⟨key, buildPart F rep A hComplete (fanAddress n key).1 (fanAddress n key).2⟩ := by
    change (Vector.ofFn (fun i : Fin (n * 2) =>
      (⟨i, buildPart F rep A hComplete (fanAddress n i).1 (fanAddress n i).2⟩ :
        Σ i : Fin (n * 2), Counted (PartGraphResult F (fanAddress n i).1 (fanAddress n i).2))))[key.val]'key.isLt = _
    exact Vector.getElem_ofFn key.isLt
  have hKey : fanAddress n ((partTable F rep hComplete A)[key.val]'key.isLt).1 = (p, j) := by
    rw [hRead, Equiv.apply_symm_apply]
  unfold partAt
  exact cast_readback (fanAddress n) (fun ij => buildPart F rep A hComplete ij.1 ij.2) hRead hKey

structure ReportedDAG (F : FanModel P R) where
  parts : (p : Fin n) → (j : Bool) → PartGraphResult F p j
  rankBound : ∀ p j, (parts p j).size ≤ 1122004 * ((n + 1) * (n.log2 + 2))

def ReportedDAG.graph {F : FanModel P R} (D : ReportedDAG F) := allCliques F D.parts _ D.rankBound

def assembleReported : Counted (ReportedDAG F) := by
  let prepared := prepareFans F rep
  let A := prepared.out
  let table := partTable F rep hComplete A
  let parts p j := (partAt F rep hComplete A table rfl p j).out
  have hBound (p : Fin n) (j : Bool) : (parts p j).size ≤ 1122004 * ((n + 1) * (n.log2 + 2)) := by
    let U := rankedPart F rep A hComplete p j
    have hk : U.size ≤ n := rankedPart_size_le F rep A hComplete p j
    have hn : n ≠ 0 := fun he => Nat.not_lt_zero _ (p.isLt.trans_le he.le)
    have hi : U.size.log2 ≤ n.log2 := by
      by_cases hz : U.size = 0
      · simp [hz]
      · exact (Nat.le_log2 hn).mpr ((Nat.log2_self_le hz).trans hk)
    change (partAt F rep hComplete A table rfl p j).out.size ≤ _
    rw [partAt_eq]
    exact (partGraphResult_size F p j U).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hi 2)))
  exact ⟨⟨parts, hBound⟩, prepared.steps + (table.toList.map (fun e => e.2.steps)).sum + 8 * n + 4⟩

theorem assembleReported_correct : (assembleReported F rep hComplete).out.graph.Represents (CanonicalVisibilityWord P R) :=
  allCliques_represents F _ _ _

theorem assembleReported_unambiguous : (assembleReported F rep hComplete).out.graph.Unambiguous :=
  allCliques_unambiguous F _ _ _

end
end ConvexLean.PolygonVisibility.FanPrepare
