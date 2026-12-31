import ConvexLean.AreaPlanarSupport
import ConvexLean.RayPreprocess

/-! Build the two intercept directories for a planar lift batch. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open RaySearch (Terrain)
open RayLayout (padded mem_padded_vertices padded_slots)

noncomputable section

variable {n : ℕ}

private def slot (n i : ℕ) : Option (Fin n) := if h : i < n then some ⟨i, h⟩ else none

private theorem slot_val {i : ℕ} {v : Fin n} (h : slot n i = some v) : i = v.val := by
  unfold slot at h
  split at h
  · exact congrArg Fin.val (Option.some.inj h)
  · cases h

private theorem slot_order {i j : ℕ} {u v : Fin n} (h : i < j)
    (hu : slot n i = some u) (hv : slot n j = some v) : u < v := by
  rwa [slot_val hu, slot_val hv] at h

private def depth (n : ℕ) : ℕ := n.log2 + 1

private theorem depth_large (n : ℕ) : n < 2 ^ depth n := Nat.lt_log2_self

private theorem all_sites (n : ℕ) : (padded (slot n) 0 (depth n)).vertices = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true, mem_padded_vertices]
  exact ⟨v.val, Nat.zero_le _, (by simpa using v.isLt.trans (depth_large n)), by simp [slot, v.isLt]⟩

def preparePlanar (T : Terrain (Fin n)) : Counted (PlanarSupport T Finset.univ) := by
  let up := RayPreprocess.prepare T (slot n) slot_order 0 (depth n)
  let down := RayPreprocess.prepare (reflectHeight T) (slot n) slot_order 0 (depth n)
  let upper := (all_sites n) ▸ up.out.directory.ready.prepared
  let lower := (all_sites n) ▸ down.out.directory.ready.prepared
  by_cases hn : 0 < n
  · refine ⟨⟨upper, lower, some ⟨0, hn⟩, some ⟨n - 1, by omega⟩, ?_, ?_⟩, up.steps + down.steps + 12⟩
    · exact ⟨Finset.mem_univ _, fun u _ => Nat.zero_le u.val⟩
    · exact ⟨Finset.mem_univ _, fun u _ => by change u.val ≤ n - 1; omega⟩
  · refine ⟨⟨upper, lower, none, none, ?_, ?_⟩, up.steps + down.steps + 12⟩ <;>
      apply Finset.eq_empty_iff_forall_notMem.mpr <;> intro v _ <;> have := v.isLt <;> omega

theorem preparePlanar_steps (T : Terrain (Fin n)) :
    (preparePlanar T).steps ≤ 1004 * ((n + 1) * (n.log2 + 2)) := by
  have hUp := RayPreprocess.prepare_steps T (slot n) slot_order 0 (depth n)
  have hDown := RayPreprocess.prepare_steps (reflectHeight T) (slot n) slot_order 0 (depth n)
  have hOwn : 2 ^ depth n ≤ 2 * (n + 1) := by
    by_cases h : n = 0
    · subst n
      decide
    unfold depth
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ((Nat.log2_self_le h).trans (Nat.le_succ n))
  have hBoth : 2 ^ depth n * (depth n + 1) ≤ 2 * ((n + 1) * (n.log2 + 2)) := by
    change 2 ^ depth n * (n.log2 + 2) ≤ _
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hOwn
  have hPos : 0 < (n + 1) * (n.log2 + 2) := Nat.mul_pos (Nat.succ_pos n) (by omega)
  unfold preparePlanar
  split <;> dsimp only <;> omega

private theorem prepared_marks_cast {T : Terrain (Fin n)} {A B : Finset (Fin n)} (he : A = B)
    (p : RayRank.Prepared T A) : (he ▸ p : RayRank.Prepared T B).rootMarks.size = p.rootMarks.size := by
  subst B
  rfl

theorem preparePlanar_marks (T : Terrain (Fin n)) :
    (preparePlanar T).out.upper.rootMarks.size < 2 ^ depth n ∧
    (preparePlanar T).out.lower.rootMarks.size < 2 ^ depth n := by
  have hu := (RayPreprocess.prepare T (slot n) slot_order 0 (depth n)).out.directory.ready.marks_lt
  have hd := (RayPreprocess.prepare (reflectHeight T) (slot n) slot_order 0 (depth n)).out.directory.ready.marks_lt
  rw [padded_slots] at hu hd
  unfold preparePlanar
  split <;> dsimp only <;> simpa only [prepared_marks_cast] using And.intro hu hd

theorem preparedCoplanar_steps (T : Terrain (Fin n)) (plane : LiftPlane) (q : Point) :
    (coplanarQuery (preparePlanar T).out plane q).steps ≤ 16 * (n.log2 + 2) + 24 := by
  have h := coplanarQuery_steps (preparePlanar T).out plane q
  obtain ⟨hu, hd⟩ := preparePlanar_marks T
  have hLog (k : ℕ) (hk : k < 2 ^ depth n) : k.log2 ≤ n.log2 := by
    by_cases h0 : k = 0
    · simp [h0]
    · have hl := (Nat.log2_lt h0).mpr hk
      unfold depth at hl
      omega
  have hU := hLog _ hu
  have hD := hLog _ hd
  omega

def liftTerrain (lifts : Fin n → Lift) (hRank : StrictMono fun i => (lifts i).1.2) : Terrain (Fin n) where
  pt i := exchange (lifts i).1
  x_strict := hRank

def prepareLiftSupport (lifts : Fin n → Lift) (hRank : StrictMono fun i => (lifts i).1.2) :=
  preparePlanar (liftTerrain lifts hRank)

theorem prepareLiftSupport_verified (lifts : Fin n → Lift) (hRank : StrictMono fun i => (lifts i).1.2)
    (plane : LiftPlane) (hPlane : ∀ i, plane.Contains (lifts i)) (q : Point) :
    let plan := prepareLiftSupport lifts hRank
    let query := coplanarQuery plan.out plane q
    (match query.out with
     | none => n = 0
     | some i => ∀ j, value q (lifts j) ≤ value q (lifts i)) ∧
      plan.steps ≤ 1004 * ((n + 1) * (n.log2 + 2)) ∧ query.steps ≤ 16 * (n.log2 + 2) + 24 := by
  let T := liftTerrain lifts hRank
  let plan := preparePlanar T
  have h := coplanarQuery_correct plan.out plane lifts (fun i _ => hPlane i) (fun _ _ => rfl) q
  refine ⟨?_, preparePlanar_steps T, preparedCoplanar_steps T plane q⟩
  change (match (coplanarQuery plan.out plane q).out with | none => n = 0 | some i => ∀ j, _) 
  cases he : (coplanarQuery plan.out plane q).out with
  | none =>
    rw [he] at h
    have hCard := congrArg Finset.card h
    simpa only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] using hCard
  | some i => rw [he] at h; exact fun j => h.2 j (Finset.mem_univ j)

end
end ConvexLean.AreaEnvelope
