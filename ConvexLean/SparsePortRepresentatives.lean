import ConvexLean.SparseDagSelect
import ConvexLean.SparseCutArcs

/-! On the stored auxiliary graph, propagate one actual endpoint in
    each direction. A surviving endpoint retains a witness at the
    other side of its cut. -/

namespace ConvexLean.CutSchedule.SparsePortRepresentatives

open QueryAggregates PathRepresentation DagDP
open Cost (Counted)

abbrev StoreArc (g : Store) (a b : Fin g.size) : Prop := Arc g a.val b.val

private def reverseIndex (g : Store) (p : ℕ) : Option (Fin g.size) :=
  if h : p < g.size then some (Fin.rev ⟨p,h⟩) else none

def reverseNeighbors (g : Store) (u : Fin g.size) : List (Fin g.size) :=
  (VisibleTotals.parentKeys (g[u.rev.val].parents)).filterMap (reverseIndex g)

theorem reverseNeighbors_iff {g : Store} (hB : VisibleTotals.Binary g) {a b : Fin g.size} :
    a.rev ∈ reverseNeighbors g b.rev ↔ StoreArc g a b := by
  have hLo : b.val < g.size := b.isLt
  change a.rev ∈ (VisibleTotals.parentKeys (g[b.rev.rev.val].parents)).filterMap (reverseIndex g) ↔ _
  simp only [Fin.rev_rev, List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,he⟩
    by_cases hP : p < g.size
    · have hEa : Fin.rev ⟨p,hP⟩ = a.rev := by simpa [reverseIndex,hP] using he
      have ep : p = a.val := congrArg Fin.val (Fin.rev_inj.mp hEa)
      subst p
      exact ⟨hLo,(VisibleTotals.parentKeys_mem (hB _ hLo) _).mp hp⟩
    · simp [reverseIndex,hP] at he
  · intro hb
    exact ⟨a.val,(VisibleTotals.parentKeys_mem (hB b.val hLo) a.val).mpr hb.2,
      by simp [reverseIndex,a.isLt]⟩

def reversed (g : Store) (hF : Forward g) (hB : VisibleTotals.Binary g) : Indexed g.size where
  successors := reverseNeighbors g
  advances := by
    intro a b he
    have hab : StoreArc g b.rev a.rev := (reverseNeighbors_iff hB).mp (by simpa using he)
    exact Fin.rev_lt_rev.mp (hF hab)
  successors_nodup := by
    intro u
    apply List.pairwise_filterMap.mpr
    apply (VisibleTotals.parentKeys_nodup _).imp
    intro x y hn a ha b hb he
    by_cases hx : x < g.size
    · by_cases hy : y < g.size
      · have hx' : (Fin.rev ⟨x,hx⟩ : Fin g.size) = a := by simpa [reverseIndex,hx] using ha
        have hy' : (Fin.rev ⟨y,hy⟩ : Fin g.size) = b := by simpa [reverseIndex,hy] using hb
        exact hn (congrArg Fin.val (Fin.rev_inj.mp (hx'.trans (he.trans hy'.symm))))
      · simp [reverseIndex,hy] at hb
    · simp [reverseIndex,hx] at ha

theorem reversed_arc {g : Store} (hF : Forward g) (hB : VisibleTotals.Binary g) (a b : Fin g.size) :
    (reversed g hF hB).Arc b.rev a.rev ↔ StoreArc g a b := reverseNeighbors_iff hB

theorem forward_arc {g : Store} (hF : Forward g) (hB : VisibleTotals.Binary g) (a b : Fin g.size) :
    (reversed g hF hB).transpose.out.Arc a b ↔ StoreArc g a b := by
  simpa using ((reversed g hF hB).transpose_arc b.rev a.rev).trans (reversed_arc hF hB a b)

private theorem parentKeys_length (xs : List ℕ) : (VisibleTotals.parentKeys xs).length ≤ 2 := by
  cases xs with
  | nil => decide
  | cons a xs =>
    cases xs with
    | nil => simp [VisibleTotals.parentKeys]
    | cons b xs =>
      cases xs with
      | nil => by_cases h : a = b <;> simp [VisibleTotals.parentKeys,h]
      | cons c xs => exact (by decide : 0 ≤ 2)

theorem reversed_arcCount (g : Store) (hF : Forward g) (hB : VisibleTotals.Binary g) :
    (reversed g hF hB).arcCount ≤ 2*g.size := by
  unfold Indexed.arcCount
  rw [← List.sum_toFinset _ (List.nodup_finRange g.size)]
  have hU : (List.finRange g.size).toFinset = (Finset.univ : Finset (Fin g.size)) := by
    ext v
    simp
  rw [hU]
  calc
    _ ≤ ∑ _ : Fin g.size, 2 := Finset.sum_le_sum fun u _ =>
      (List.length_filterMap_le (f := reverseIndex g) (l := VisibleTotals.parentKeys _)).trans (parentKeys_length _)
    _ = _ := by simp [Nat.mul_comm]

structure Selection (n : ℕ) where
  incomingReverse : Vector (Option (Fin n)) n
  outgoing : Vector (Option (Fin n)) n

def source {n : ℕ} (selection : Selection n) (v : Fin n) : Option (Fin n) :=
  (selection.incomingReverse.get v.rev).map Fin.rev

def target {n : ℕ} (selection : Selection n) (v : Fin n) : Option (Fin n) :=
  selection.outgoing.get v

def choose (g : Store) (hF : Forward g) (hB : VisibleTotals.Binary g)
    (markOut markIn : Fin g.size → Bool) : Counted (Selection g.size) :=
  let rev := reversed g hF hB
  let fwd := rev.transpose
  let incoming := rev.selectReachable (markOut ∘ Fin.rev)
  let outgoing := fwd.out.selectReachable markIn
  ⟨⟨incoming.out,outgoing.out⟩,fwd.steps+incoming.steps+outgoing.steps⟩

theorem choose_steps (g : Store) (hF : Forward g) (hB : VisibleTotals.Binary g)
    (markOut markIn : Fin g.size → Bool) :
    (choose g hF hB markOut markIn).steps ≤ 140*g.size+20 := by
  have hArcs := reversed_arcCount g hF hB
  simp only [choose,Indexed.transpose_steps,Indexed.selectReachable_steps,Indexed.transpose_arcCount]
  omega

private theorem change_walk {V : Type*} {r s : V → V → Prop}
    (h : ∀ a b, r a b → s a b) {a b : V} {path : List V} (hw : Walk r a b path) : Walk s a b path := by
  induction hw with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons (h _ _ ha) ih

private theorem reverse_walk_exists {V : Type*} {r s : V → V → Prop} (flip : V → V)
    (h : ∀ a b, r a b → s (flip b) (flip a)) {a b : V} {path : List V} (hw : Walk r a b path) :
    ∃ reversed, Walk s (flip b) (flip a) reversed := by
  induction hw with
  | nil => exact ⟨[],.nil _⟩
  | cons ha _ ih =>
    obtain ⟨rev,hRev⟩ := ih
    exact ⟨_,hRev.append (.cons (h _ _ ha) (.nil _))⟩

theorem source_spec {g : Store} (hF : Forward g) (hB : VisibleTotals.Binary g)
    (markOut markIn : Fin g.size → Bool) {u v : Fin g.size}
    (h : source (choose g hF hB markOut markIn).out v = some u) :
    markOut u = true ∧ ∃ path, Walk (StoreArc g) u v path := by
  let D := reversed g hF hB
  let tag := (markOut ∘ Fin.rev)
  change ((D.selectReachable tag).out.get v.rev).map Fin.rev = some u at h
  obtain ⟨w,hW,hU⟩ := Option.map_eq_some_iff.mp h
  have hE := D.selectReachable_spec tag v.rev
  rw [hW] at hE
  obtain ⟨marked,path,hPath⟩ := hE
  have hRel (a b : Fin g.size) (he : D.Arc a b) : StoreArc g b.rev a.rev :=
    (reversed_arc hF hB b.rev a.rev).mp (by simpa using he)
  obtain ⟨trace,hTrace⟩ := reverse_walk_exists Fin.rev hRel hPath
  exact ⟨by simpa [tag,hU] using marked, trace, by simpa [hU] using hTrace⟩

theorem target_spec {g : Store} (hF : Forward g) (hB : VisibleTotals.Binary g)
    (markOut markIn : Fin g.size → Bool) {u v : Fin g.size}
    (h : target (choose g hF hB markOut markIn).out u = some v) :
    markIn v = true ∧ ∃ path, Walk (StoreArc g) u v path := by
  let D := (reversed g hF hB).transpose.out
  have hE := D.selectReachable_spec markIn u
  change (D.selectReachable markIn).out.get u = some v at h
  rw [h] at hE
  obtain ⟨hMarked,path,hPath⟩ := hE
  exact ⟨hMarked,path,change_walk (fun a b => (forward_arc hF hB a b).mp) hPath⟩

theorem source_complete {g : Store} (hF : Forward g) (hB : VisibleTotals.Binary g)
    (markOut markIn : Fin g.size → Bool) {u v : Fin g.size} {path : List (Fin g.size)}
    (h : Walk (StoreArc g) u v path) (hU : markOut u = true) :
    (source (choose g hF hB markOut markIn).out v).isSome := by
  let D := reversed g hF hB
  let tag := (markOut ∘ Fin.rev)
  obtain ⟨trace,hTrace⟩ := reverse_walk_exists Fin.rev
    (s := D.Arc) (fun a b => (reversed_arc hF hB a b).mpr) h
  have hm : tag u.rev = true := by simpa [tag] using hU
  have he := D.selectReachable_complete tag hTrace hm
  change ((D.selectReachable tag).out.get v.rev |>.map Fin.rev).isSome
  simpa using he

theorem target_complete {g : Store} (hF : Forward g) (hB : VisibleTotals.Binary g)
    (markOut markIn : Fin g.size → Bool) {u v : Fin g.size} {path : List (Fin g.size)}
    (h : Walk (StoreArc g) u v path) (hV : markIn v = true) :
    (target (choose g hF hB markOut markIn).out u).isSome := by
  let D := (reversed g hF hB).transpose.out
  change ((D.selectReachable markIn).out.get u).isSome
  exact D.selectReachable_complete markIn (change_walk (fun a b => (forward_arc hF hB a b).mpr) h) hV

theorem walk_to_fin {g : Store} {a b : ℕ} {path : List ℕ}
    (h : Walk (Arc g) a b path) (ha : a < g.size) (hb : b < g.size) :
    ∃ trace, Walk (StoreArc g) ⟨a,ha⟩ ⟨b,hb⟩ trace := by
  induction h with
  | nil => exact ⟨[],.nil _⟩
  | cons hArc hTail ih =>
    obtain ⟨trace,hTrace⟩ := ih hArc.1 hb
    exact ⟨_,.cons hArc hTrace⟩

theorem walk_to_nat {g : Store} {a b : Fin g.size} {path : List (Fin g.size)}
    (h : Walk (StoreArc g) a b path) : Walk (Arc g) a.val b.val (path.map Fin.val) := by
  induction h with
  | nil => exact .nil _
  | cons hArc hTail ih => exact .cons hArc ih

end ConvexLean.CutSchedule.SparsePortRepresentatives
