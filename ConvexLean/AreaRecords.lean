import ConvexLean.AreaBuckets
import ConvexLean.Directions

/-! Generate and sort the write/query records carried by the dyadic area
buckets. Records retain the original write and query identifiers. -/

namespace ConvexLean.AreaBuckets

open Cost (Counted)
open AreaBlocks (Key runWriteKeys runQueryKeys)

structure Record (A : Type) where
  key : Key
  id : A

private abbrev KeyOrder := (Nat ×ₗ Nat) ×ₗ (Nat ×ₗ Nat)

def orderingKey (k : Key) : KeyOrder :=
  toLex (toLex (k.1.height, k.1.base), toLex (k.2.height, k.2.base))

theorem orderingKey_injective : Function.Injective orderingKey := by
  rintro ⟨⟨t, h⟩, ⟨k, l⟩⟩ ⟨⟨t', h'⟩, ⟨k', l'⟩⟩ he
  simp only [orderingKey, toLex_inj, Prod.mk.injEq] at he
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := he
  rfl

def emitWrite (c : Cut) (w : Write) : Counted (List (Record (Sum Write Query))) :=
  let keys := runWriteKeys w.start w.stop w.key c.time.base c.time.height c.key.base c.key.height
  ⟨keys.out.map (fun k => ⟨k, .inl w⟩), keys.steps + 8 * keys.out.length + 4⟩

def emitQuery (c : Cut) (q : Query) : Counted (List (Record (Sum Write Query))) :=
  let keys := runQueryKeys q.time q.lo q.hi c.time.base c.time.height c.key.base c.key.height
  ⟨keys.out.map (fun k => ⟨k, .inr q⟩), keys.steps + 8 * keys.out.length + 4⟩

theorem emitWrite_mem_iff (c : Cut) (w : Write) (k : Key) :
    Record.mk k (Sum.inl w : Sum Write Query) ∈ (emitWrite c w).out ↔
      k ∈ AreaBlocks.writeKeys w.start w.stop w.key c.time.base c.time.height c.key.base c.key.height := by
  simp [emitWrite, AreaBlocks.runWriteKeys_out]

theorem emitQuery_mem_iff (c : Cut) (q : Query) (k : Key) :
    Record.mk k (Sum.inr q : Sum Write Query) ∈ (emitQuery c q).out ↔ k ∈ c.queryAt q := by
  simp [emitQuery, AreaBlocks.runQueryKeys_out, Cut.queryAt]

private def recordKey {A : Type} (r : Record A) : KeyOrder := orderingKey r.key

private def leRecord {A : Type} (a b : Record A) : Bool := decide (recordKey a ≤ recordKey b)

private def groupRecords {A : Type} : List (Record A) → Counted (List (List (Record A)))
  | [] => ⟨[], 4⟩
  | a :: as =>
    let rest := groupRecords as
    ⟨Directions.pushGroup recordKey a rest.out, rest.steps + 48⟩

private theorem groupRecords_spec {A : Type} (records : List (Record A)) :
    (groupRecords records).out = Directions.groupByKey recordKey records ∧
    (groupRecords records).steps = 48 * records.length + 4 := by
  induction records with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih => simp [groupRecords, Directions.groupByKey, ih, Nat.mul_add, Nat.add_comm, Nat.add_left_comm]

def sortGroups {A : Type} (records : List (Record A)) : Counted (List (List (Record A))) :=
  let sorted := Cost.sort leRecord 48 records
  let grouped := groupRecords sorted.out
  ⟨grouped.out, sorted.steps + grouped.steps + 4⟩

theorem sortGroups_spec {A : Type} (records : List (Record A)) :
    (sortGroups records).out.flatten.Perm records ∧ Directions.Grouped recordKey (sortGroups records).out := by
  let sorted := Cost.sort leRecord 48 records
  have hPair := Cost.sort_pairwise leRecord 48 records
    (by intro a b c h₁ h₂; exact decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂)))
    (by intro a b; simp only [leRecord, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
  simp only [sortGroups, (groupRecords_spec _).1, Directions.flatten_groupByKey]
  exact ⟨Cost.sort_perm leRecord 48 records,
    Directions.groupByKey_grouped recordKey sorted.out (hPair.imp fun h => of_decide_eq_true h)⟩

theorem sortGroups_steps {A : Type} (records : List (Record A)) : (sortGroups records).steps ≤
    144 * (records.length.log2 + 2) * max 1 records.length + 48 * records.length + 8 := by
  have h := Cost.sort_steps_log leRecord 48 records
  change (Cost.sort leRecord 48 records).steps ≤
    144 * (records.length.log2 + 2) * max 1 records.length at h
  have hPerm := Cost.sort_perm leRecord 48 records
  simp only [sortGroups, (groupRecords_spec _).2, hPerm.length_eq]
  omega

end ConvexLean.AreaBuckets
