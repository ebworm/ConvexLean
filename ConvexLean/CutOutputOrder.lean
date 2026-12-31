import ConvexLean.CutPortCodes
import ConvexLean.VisibleReach

/-! An edge's ordered port key is its opposite dyadic sibling and its
    position in that cut. The key is monotone across the real neighbor
    list and identifies the full port code at a fixed vertex. -/

namespace ConvexLean.DyadicCuts.CutOutputOrder

open CutSchedule OrderedGraph

abbrev PortKey := ℕ × WithBot ℕ

def Earlier (a b : PortKey) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

def NoLater (a b : PortKey) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2

theorem Earlier.not_reverse {a b : PortKey} (h : Earlier a b) : ¬ NoLater b a := by
  rintro (hb | ⟨hb, hTime⟩)
  · exact hb.not_ge (h.elim Nat.le_of_lt (fun h => h.1.le))
  · rcases h with hLt | ⟨_, hLt⟩
    · exact hLt.ne hb.symm
    · exact hLt.not_ge hTime

theorem noLater_antisymm {a b : PortKey} (ha : NoLater a b) (hb : NoLater b a) : a = b := by
  rcases ha with h | ⟨h, hTime⟩
  · exact False.elim (Earlier.not_reverse (Or.inl h) hb)
  · rcases hb with h' | ⟨_, hTime'⟩
    · exact False.elim (h'.ne h.symm)
    · exact Prod.ext h (le_antisymm hTime hTime')

def outKey {H : ℕ} : Option (CutIndex H × WithBot ℕ) → PortKey
  | none => (0, ⊥)
  | some (i,t) => (i.1.val,t)

def inKey {H : ℕ} : Option (CutIndex H × Option Operation) → PortKey
  | some (i, some (.query _ lo _)) => (H-(i.1.val+1), (lo : WithBot ℕ))
  | _ => (0, ⊥)

theorem departure_mono (A : Arrays) (key : ℕ) {y z : ℕ} (h : y ≤ z) :
    departure A key y ≤ departure A key z := by
  apply Finset.max_mono
  intro t ht
  obtain ⟨hRange,hW⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp hRange).trans_le (Nat.succ_le_succ h)), hW⟩

private theorem equal_left_cut {n H : ℕ} {i j : CutIndex H} {v : Fin n}
    (hi : v ∈ (cut i).left) (hj : v ∈ (cut j).left) (he : i.1.val = j.1.val) : i = j := by
  obtain ⟨a,p⟩ := i
  obtain ⟨b,q⟩ := j
  have hab : a = b := Fin.ext he
  subst b
  have hP := (left_iff ⟨a,p⟩ v).mp hi
  have hQ := (left_iff ⟨a,q⟩ v).mp hj
  change v.val / 2 ^ a.val = 2*p.val at hP
  change v.val / 2 ^ a.val = 2*q.val at hQ
  have eqVal : p.val = q.val := by omega
  cases Fin.ext eqVal
  rfl

private theorem equal_right_cut {n H : ℕ} {i j : CutIndex H} {v : Fin n}
    (hi : v ∈ (cut i).right) (hj : v ∈ (cut j).right) (he : i.1.val = j.1.val) : i = j := by
  obtain ⟨a,p⟩ := i
  obtain ⟨b,q⟩ := j
  have hab : a = b := Fin.ext he
  subst b
  have hP := (right_iff ⟨a,p⟩ v).mp hi
  have hQ := (right_iff ⟨a,q⟩ v).mp hj
  change v.val / 2 ^ a.val = 2*p.val+1 at hP
  change v.val / 2 ^ a.val = 2*q.val+1 at hQ
  have eqVal : p.val = q.val := by omega
  cases Fin.ext eqVal
  rfl

theorem right_siblings_order {n H : ℕ} {i j : CutIndex H} {v y z : Fin n}
    (h : i.1.val < j.1.val) (hvi : v ∈ (cut i).left) (hvj : v ∈ (cut j).left)
    (hy : y ∈ (cut i).right) (hz : z ∈ (cut j).right) : y < z := by
  have hLeft := VisibleReach.left_nesting h ((padded_left_iff i v).mpr hvi)
    ((padded_left_iff j v).mpr hvj) ((padded_right_iff i y).mpr hy)
  exact (cut j).separated _ ((padded_left_iff j y).mp hLeft) _ hz

theorem left_siblings_order {n H : ℕ} {i j : CutIndex H} {v x z : Fin n}
    (h : i.1.val < j.1.val) (hvi : v ∈ (cut i).right) (hvj : v ∈ (cut j).right)
    (hx : x ∈ (cut i).left) (hz : z ∈ (cut j).left) : z < x := by
  have hRight := VisibleReach.right_nesting h ((padded_right_iff i v).mpr hvi)
    ((padded_right_iff j v).mpr hvj) ((padded_left_iff i x).mpr hx)
  exact (cut j).separated _ hz _ ((padded_right_iff j x).mp hRight)

variable {n H : ℕ} {G : OrderedGraph (Fin n)}

theorem outKey_mono (F : CutFamily G H) (hPad : n ≤ 2 ^ H) {v y z : Fin n}
    (hy : G.edge v y) (hz : G.edge v z) (hYZ : y ≤ z) :
    NoLater (outKey (F.outCode hPad v y)) (outKey (F.outCode hPad v z)) := by
  obtain ⟨i, ⟨hvi, hyi⟩, _⟩ := separates_uniquely hPad (G.edge_lt hy)
  obtain ⟨j, ⟨hvj, hzj⟩, _⟩ := separates_uniquely hPad (G.edge_lt hz)
  rw [F.outCode_at hPad hvi hyi, F.outCode_at hPad hvj hzj]
  change i.1.val < j.1.val ∨ i.1.val = j.1.val ∧ _ ≤ _
  rcases lt_trichotomy i.1.val j.1.val with hLt | hEq | hGt
  · exact Or.inl hLt
  · have he := equal_left_cut hvi hvj hEq
    subst j
    refine Or.inr ⟨rfl, departure_mono _ _ ?_⟩
    exact Nat.sub_le_sub_right hYZ _
  · exact (hYZ.not_gt (right_siblings_order hGt hvj hvi hzj hyi)).elim

theorem outKey_eq_iff (F : CutFamily G H) (hPad : n ≤ 2 ^ H) {v y z : Fin n}
    (hy : G.edge v y) (hz : G.edge v z) :
    outKey (F.outCode hPad v y) = outKey (F.outCode hPad v z) ↔
      F.outCode hPad v y = F.outCode hPad v z := by
  refine ⟨?_, congrArg outKey⟩
  intro h
  obtain ⟨i, ⟨hvi, hyi⟩, _⟩ := separates_uniquely hPad (G.edge_lt hy)
  obtain ⟨j, ⟨hvj, hzj⟩, _⟩ := separates_uniquely hPad (G.edge_lt hz)
  rw [F.outCode_at hPad hvi hyi, F.outCode_at hPad hvj hzj] at h ⊢
  have he := equal_left_cut hvi hvj (congrArg Prod.fst h)
  subst j
  exact congrArg (fun t => some (i,t)) (congrArg Prod.snd h)

theorem outCode_consecutive (F : CutFamily G H) (hPad : n ≤ 2 ^ H) {v y z w : Fin n}
    (hy : G.edge v y) (hz : G.edge v z) (hw : G.edge v w) (hYZ : y ≤ z) (hZW : z ≤ w)
    (he : F.outCode hPad v y = F.outCode hPad v w) :
    F.outCode hPad v y = F.outCode hPad v z := by
  apply (outKey_eq_iff F hPad hy hz).mp
  have h₁ := outKey_mono F hPad hy hz hYZ
  have h₂ := outKey_mono F hPad hz hw hZW
  rw [← he] at h₂
  exact noLater_antisymm h₁ h₂

def lowerKey : Operation → ℕ
  | .query _ lo _ => lo
  | .write .. => 0

def upperKey : Operation → ℕ
  | .query _ _ hi => hi
  | .write .. => 0

theorem partition_right_to_left (y stop : ℕ) (boundaries : List ℕ) :
    (partition y stop boundaries).Pairwise (fun a b => upperKey b ≤ lowerKey a) := by
  induction boundaries generalizing stop with
  | nil => by_cases h : stop = 0 <;> simp [partition,h]
  | cons b bs ih =>
    by_cases h : 0 < b ∧ b < stop
    · rw [partition, ite_eq_left h, List.pairwise_cons]
      refine ⟨?_, ih b⟩
      intro op ho
      obtain ⟨lo,hi,rfl,_,hHi⟩ := partition_nonempty y b bs ho
      exact hHi
    · simpa only [partition, ite_eq_right h] using ih stop

theorem row_queries_separated {A : Arrays} {y l₁ r₁ l₂ r₂ : ℕ}
    (h₁ : Operation.query y l₁ r₁ ∈ (program A).out)
    (h₂ : Operation.query y l₂ r₂ ∈ (program A).out) :
    Operation.query y l₁ r₁ = .query y l₂ r₂ ∨ r₁ ≤ l₂ ∨ r₂ ≤ l₁ := by
  obtain ⟨last, hg, hQ⟩ := row_query_iff.mp ((program_mem A).mp h₁).2
  obtain ⟨last', hg', hQ'⟩ := row_query_iff.mp ((program_mem A).mp h₂).2
  have he : last = last' := Option.some.inj (hg.symm.trans hg')
  subst last'
  change Operation.query y l₁ r₁ ∈ partition y (last+1) (keysOf .split (eventsAt A y)) at hQ
  change Operation.query y l₂ r₂ ∈ partition y (last+1) (keysOf .split (eventsAt A y)) at hQ'
  have hOrder := partition_right_to_left y (last+1) (keysOf .split (eventsAt A y))
  obtain ⟨p,hp,hVal₁⟩ := List.mem_iff_getElem.mp hQ
  obtain ⟨q,hq,hVal₂⟩ := List.mem_iff_getElem.mp hQ'
  rcases lt_trichotomy p q with hl | rfl | hl
  · have h := hOrder.rel_getElem_of_lt hp hq hl
    rw [hVal₁,hVal₂] at h
    exact Or.inr (Or.inr h)
  · exact Or.inl (hVal₁.symm.trans hVal₂)
  · have h := hOrder.rel_getElem_of_lt hq hp hl
    rw [hVal₁,hVal₂] at h
    exact Or.inr (Or.inl h)

theorem inCode_query (F : CutFamily G H) (hPad : n ≤ 2 ^ H) {i : CutIndex H} {x v : Fin n}
    (hEdge : G.edge x v) (hx : x ∈ (cut i).left) (hv : v ∈ (cut i).right) :
    ∃ lo hi, F.inCode hPad v x = some (i, some (.query (v.val-(base i+side i)) lo hi)) ∧
      Operation.query (v.val-(base i+side i)) lo hi ∈ (program (F.arrays i)).out ∧
      lo ≤ x.val-base i ∧ x.val-base i < hi := by
  let lx := x.val - base i
  let ry := v.val - (base i + side i)
  have hxRaw := Finset.mem_Ico.mp ((padded_left_iff i x).mpr hx)
  have hvRaw := Finset.mem_Ico.mp ((padded_right_iff i v).mpr hv)
  have hxB : lx < (F.arrays i).side := by rw [F.side_eq]; dsimp [lx]; omega
  have hvB : ry < (F.arrays i).side := by rw [F.side_eq]; dsimp [ry]; omega
  have hxEq : base i + lx = x.val := Nat.add_sub_of_le hxRaw.1
  have hvEq : base i + side i + ry = v.val := Nat.add_sub_of_le hvRaw.1
  have hE : G.padNat.edge (base i+lx) (base i+(F.arrays i).side+ry) := by
    rw [F.side_eq, hxEq,hvEq]
    exact (padNat_edge G).mpr hEdge
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (Offset.arrival_some (F.models i) hxB hvB hE)
  obtain ⟨lo,hi,rfl,hMem,hLo,hHi⟩ := arrival_spec hq
  exact ⟨lo,hi,(F.inCode_at hPad hx hv).trans (congrArg (fun q => some (i,q)) hq),hMem,hLo,hHi⟩

theorem inKey_mono (F : CutFamily G H) (hPad : n ≤ 2 ^ H) {v x z : Fin n}
    (hx : G.edge x v) (hz : G.edge z v) (hXZ : x ≤ z) :
    NoLater (inKey (F.inCode hPad v x)) (inKey (F.inCode hPad v z)) := by
  obtain ⟨i, ⟨hxi, hvi⟩, _⟩ := separates_uniquely hPad (G.edge_lt hx)
  obtain ⟨j, ⟨hzj, hvj⟩, _⟩ := separates_uniquely hPad (G.edge_lt hz)
  obtain ⟨lo,hi,hCode,hWrite,hLo,hHi⟩ := inCode_query F hPad hx hxi hvi
  obtain ⟨lo',hi',hCode',hWrite',hLo',hHi'⟩ := inCode_query F hPad hz hzj hvj
  rcases lt_trichotomy i.1.val j.1.val with hLt | hEq | hGt
  · exact (hXZ.not_gt (left_siblings_order hLt hvi hvj hxi hzj)).elim
  · have he := equal_right_cut hvi hvj hEq
    subst j
    rw [hCode,hCode']
    have hLocal : lo ≤ lo' := by
      rcases row_queries_separated hWrite hWrite' with he | hBefore | hAfter
      · cases he
        exact le_rfl
      · omega
      · have hSub : x.val-base i ≤ z.val-base i := Nat.sub_le_sub_right hXZ _
        omega
    exact Or.inr ⟨rfl, WithBot.coe_le_coe.mpr hLocal⟩
  · rw [hCode,hCode']
    have hiH := i.1.isLt
    have hjH := j.1.isLt
    exact Or.inl (show H-(i.1.val+1) < H-(j.1.val+1) by omega)

theorem inKey_eq_iff (F : CutFamily G H) (hPad : n ≤ 2 ^ H) {v x z : Fin n}
    (hx : G.edge x v) (hz : G.edge z v) :
    inKey (F.inCode hPad v x) = inKey (F.inCode hPad v z) ↔
      F.inCode hPad v x = F.inCode hPad v z := by
  refine ⟨?_, congrArg inKey⟩
  intro h
  obtain ⟨i, ⟨hxi, hvi⟩, _⟩ := separates_uniquely hPad (G.edge_lt hx)
  obtain ⟨j, ⟨hzj, hvj⟩, _⟩ := separates_uniquely hPad (G.edge_lt hz)
  obtain ⟨lo,hi,hCode,hWrite,hLo,hHi⟩ := inCode_query F hPad hx hxi hvi
  obtain ⟨lo',hi',hCode',hWrite',hLo',hHi'⟩ := inCode_query F hPad hz hzj hvj
  rw [hCode,hCode'] at h ⊢
  have hDepth : H-(i.1.val+1) = H-(j.1.val+1) := congrArg Prod.fst h
  have hiH := i.1.isLt
  have hjH := j.1.isLt
  have he := equal_right_cut hvi hvj (by omega : i.1.val = j.1.val)
  subst j
  have hLower : lo = lo' := WithBot.coe_injective (congrArg Prod.snd h)
  rcases row_queries_separated hWrite hWrite' with he | hBefore | hAfter
  · rw [he]
  · omega
  · omega

theorem inCode_consecutive (F : CutFamily G H) (hPad : n ≤ 2 ^ H) {v x z w : Fin n}
    (hx : G.edge x v) (hz : G.edge z v) (hw : G.edge w v) (hXZ : x ≤ z) (hZW : z ≤ w)
    (he : F.inCode hPad v x = F.inCode hPad v w) :
    F.inCode hPad v x = F.inCode hPad v z := by
  apply (inKey_eq_iff F hPad hx hz).mp
  have h₁ := inKey_mono F hPad hx hz hXZ
  have h₂ := inKey_mono F hPad hz hw hZW
  rw [← he] at h₂
  exact noLater_antisymm h₁ h₂

end ConvexLean.DyadicCuts.CutOutputOrder
