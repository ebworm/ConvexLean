import ConvexLean.AnchorCrossLower

/-! The cross-anchor lower bound for empty pentagons. Removing each twin
from a perturbed hexagon instance leaves the five-letter witnesses and
the interior point that blocks a cross-anchor splice. -/

namespace ConvexLean.AnchorArc

open DyadicWitnesses PathRepresentation

noncomputable section

variable {H : ℕ}

private abbrev PentSite (H : ℕ) := TerrainVertex H ⊕ (TerrainVertex H × Bool)

private def pentSiteName (H : ℕ) : PentSite H ≃ Fin (3 * 2 ^ H) := Fintype.equivFinOfCardEq (by
  simp only [PentSite,TerrainVertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring)

private def pentSiteEmbed (H : ℕ) : PentSite H ↪ Site H where
  toFun
    | .inl v => .inl v
    | .inr (i,right) => .inr (i,if right then 2 else 0)
  inj' := by
    rintro (a | ⟨i,right⟩) (b | ⟨j,last⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · cases right <;> cases last <;> simp_all

private def pentEmbed (H : ℕ) : Fin (3 * 2 ^ H) ↪ Fin (4 * 2 ^ H) :=
  ((pentSiteName H).symm.toEmbedding.trans (pentSiteEmbed H)).trans (siteName H).toEmbedding

private def pentInput (P : Input (4 * 2 ^ H)) : Input (3 * 2 ^ H) :=
  ⟨P.pt ∘ pentEmbed H,P.distinct.comp (pentEmbed H).injective⟩

private def pentRemote (v : TerrainVertex H) : Fin (3 * 2 ^ H) := pentSiteName H (.inl v)

private def pentAnchor (v : TerrainVertex H) (right : Bool) : Fin (3 * 2 ^ H) :=
  pentSiteName H (.inr (v,right))

@[simp] private theorem pentEmbed_remote (v : TerrainVertex H) :
    pentEmbed H (pentRemote v) = siteName H (.inl v) := by
  simp [pentEmbed,pentRemote,pentSiteEmbed]
  rfl

@[simp] private theorem pentEmbed_anchor (v : TerrainVertex H) (r : Bool) :
    pentEmbed H (pentAnchor v r) = siteName H (.inr (v,if r then 2 else 0)) := by
  simp [pentEmbed,pentAnchor,pentSiteEmbed]
  rfl

private def pentFamily (H : ℕ) : SpliceFamily (TerrainVertex H × Witness H) (Fin (3 * 2 ^ H)) where
  before s := [pentAnchor s.1 false,pentRemote s.2.left]
  middle s := pentRemote s.2.middle
  after s := [pentRemote s.2.right,pentAnchor s.1 true]

private def pentWord (i : TerrainVertex H) (w : Witness H) : List (Fin (3 * 2 ^ H)) :=
  (pentFamily H).cross (i,w) (i,w)

private theorem pentWord_lift (i : TerrainVertex H) (w : Witness H) :
    List.Sublist ((pentWord i w).map (pentEmbed H)) (witnessWord i w) := by
  change List.Sublist [pentEmbed H (pentAnchor i false),pentEmbed H (pentRemote w.left),
    pentEmbed H (pentRemote w.middle),pentEmbed H (pentRemote w.right),pentEmbed H (pentAnchor i true)] _
  rw [pentEmbed_anchor,pentEmbed_remote,pentEmbed_remote,pentEmbed_remote,pentEmbed_anchor]
  exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil)))))

def StandardPentagon {n : ℕ} (P : Input n) (vs : List (Fin n)) : Prop :=
  vs.length = 5 ∧ vs.Nodup ∧ CCW P vs ∧ InEmptyConvexPosition P vs.toFinset ∧
    ∀ v ∈ vs.tail, ∀ first ∈ vs.head?, (P.pt first).1 < (P.pt v).1

private theorem pentWord_standard {P : Input (4 * 2 ^ H)} (M : CrossAnchorModel H P)
    (i : TerrainVertex H) (w : Witness H) : StandardPentagon (pentInput P) (pentWord i w) := by
  let vs := pentWord i w
  have hLen : vs.length = 5 := rfl
  have hLift := pentWord_lift i w
  obtain ⟨_,hNo,hTurn,hEmpty,_⟩ := witnessWord_standard M i w
  have hCcw : CCW (pentInput P) vs := by
    intro a b c hTri
    exact hTurn _ _ _ ((hTri.map (pentEmbed H)).trans hLift)
  have hSets : pts (pentInput P) vs.toFinset ⊆ pts P (witnessWord i w).toFinset := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := hz
    refine ⟨pentEmbed H v,List.mem_toFinset.mpr (hLift.subset (List.mem_map.mpr ⟨v,?_,rfl⟩)),rfl⟩
    exact List.mem_toFinset.mp hv
  have hEnough : 3 ≤ vs.length := by rw [hLen]; decide
  refine ⟨hLen,List.Nodup.of_map _ (hLift.nodup hNo),hCcw,⟨position_of_ccw hCcw hEnough,?_⟩,?_⟩
  · exact fun v hv => hEmpty.2 (pentEmbed H v) (interior_mono (convexHull_mono hSets) hv)
  · intro v hv first hf
    have hHead : vs.head? = some (pentAnchor i false) := rfl
    rw [hHead] at hf
    have hEq := Option.mem_some_iff.mp hf
    have hf' : first = pentAnchor i false := hEq.symm
    subst first
    have hVs : vs.tail = [pentRemote w.left,pentRemote w.middle,pentRemote w.right,pentAnchor i true] := rfl
    have hHs : (witnessWord i w).tail =
        [siteName H (.inl w.left),siteName H (.inl w.middle),siteName H (.inl w.right),
          siteName H (.inr (i,1)),siteName H (.inr (i,2))] := rfl
    have hV : pentEmbed H v ∈ (witnessWord i w).tail := by
      rw [hVs] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [hHs]
    simpa only [pentInput,Function.comp_apply,pentEmbed_anchor,ite_false,Bool.false_eq_true] using
      witnessWord_leftmost M i w (pentEmbed H v) hV

private theorem pentagon_emissions {P : Input (4 * 2 ^ H)} (M : CrossAnchorModel H P)
    {N : Type*} [Fintype N] (D : LabeledDAG N (Fin (3 * 2 ^ H)))
    (hAccept : ∀ i w, D.Spells (pentWord i w))
    (hSound : ∀ vs, D.Spells vs → CCW (pentInput P) vs ∧ IsEmptyHull (pentInput P) vs.toFinset) :
    ((2 : ℝ) ^ H) * (((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20)) ≤
      (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  have hForbidTurn (i j : TerrainVertex H) (u v : Witness H)
      (hTurn : orient ((finiteTerrain H).pt u.left) ((finiteTerrain H).pt u.middle) ((finiteTerrain H).pt v.right) < 0)
      (hSpells : D.Spells ((pentFamily H).cross (i,u) (j,v))) : False := by
    let p := pentRemote u.left
    let b := pentRemote u.middle
    let q := pentRemote v.right
    have hSub : List.Sublist [p,b,q] ((pentFamily H).cross (i,u) (j,v)) :=
      .cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))
    have hCcw := (hSound _ hSpells).1 p b q hSub
    change 0 < orient (P.pt (pentEmbed H p)) (P.pt (pentEmbed H b)) (P.pt (pentEmbed H q)) at hCcw
    simp only [p,b,q,pentEmbed_remote] at hCcw
    exact (M.remoteTurn u.left u.middle v.right hTurn).not_gt hCcw
  have hForbidMixed (i j : TerrainVertex H) (hij : i < j) (w : Witness H)
      (hSpells : D.Spells ((pentFamily H).cross (i,w) (j,w))) : False := by
    let xs := (pentFamily H).cross (i,w) (j,w)
    have hFirst : pentAnchor i false ∈ xs.toFinset := by simp [xs,pentFamily,SpliceFamily.cross]
    have hRemote : pentRemote w.left ∈ xs.toFinset := by simp [xs,pentFamily,SpliceFamily.cross]
    have hLast : pentAnchor j true ∈ xs.toFinset := by simp [xs,pentFamily,SpliceFamily.cross]
    have hInterior : (pentInput P).pt (pentAnchor i true) ∈ interior (Projection.triangle
        ((pentInput P).pt (pentAnchor i false)) ((pentInput P).pt (pentRemote w.left))
        ((pentInput P).pt (pentAnchor j true))) := by
      simpa [pentInput] using M.mixed hij w
    exact interior_triangle_forbids_empty hFirst hRemote hLast hInterior (hSound _ hSpells).2
  have hCount := (pentFamily H).lower_bound D (fun ⟨i,w⟩ => hAccept i w) (by
    rintro ⟨i,u⟩ ⟨j,v⟩ hNe hMid ⟨hIJ,hJI⟩
    have hm : u.middle = v.middle := Sum.inl.inj ((pentSiteName H).injective hMid)
    by_cases hEq : u = v
    · subst v
      have hNe' : i ≠ j := fun he => hNe (Prod.ext he rfl)
      rcases lt_or_gt_of_ne hNe' with hIJ' | hJI'
      · exact hForbidMixed i j hIJ' u hIJ
      · exact hForbidMixed j i hJI' u hJI
    · rcases cross_negative u v hEq hm with hUV | hVU
      · exact hForbidTurn i j u v hUV hIJ
      · exact hForbidTurn j i v u hVU hJI)
  have hReal : ((2 : ℝ) ^ H) * (Fintype.card (Witness H) : ℝ) ≤ (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
    simp only [Fintype.card_prod,TerrainVertex,Fintype.card_fin] at hCount
    exact_mod_cast hCount
  exact (mul_le_mul_of_nonneg_left (witness_card H) (by positivity)).trans hReal

/-- A general-position instance on `3 * 2^H` points with an
empty-pentagon-only canonical representation lower bound. The DAG may
use more than one path for a pentagon. -/
theorem exists_emptyPentagon_crossAnchor_lower_bound (H : ℕ) :
    ∃ P : Input (3 * 2 ^ H), Projection.GeneralPosition P ∧ Function.Injective (fun v => (P.pt v).1) ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (3 * 2 ^ H))),
        D.Represents (StandardPentagon P) →
        ((2 : ℝ) ^ H) * (((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20)) ≤
          (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  obtain ⟨P,M⟩ := exists_crossAnchorModel H
  have hGP : Projection.GeneralPosition (pentInput P) := by
    intro a b c hab hac hbc
    exact M.generalPosition (pentEmbed H a) (pentEmbed H b) (pentEmbed H c)
      (fun h => hab ((pentEmbed H).injective h)) (fun h => hac ((pentEmbed H).injective h))
      (fun h => hbc ((pentEmbed H).injective h))
  refine ⟨pentInput P,hGP,M.distinctX.comp (pentEmbed H).injective,
    fun N _ D hD => pentagon_emissions M D (fun i w => (hD _).mpr (pentWord_standard M i w)) ?_⟩
  intro vs hv
  have h := (hD vs).mp hv
  exact ⟨h.2.2.1,h.2.2.2.1.2⟩

/-- On the constructed family, (m = 2^H) and (H = \log_2 m).
The bound below is an explicit multiple of (m^2 \log_2 m). -/
theorem exists_emptyPentagon_log_lower_bound (H : ℕ) (hH : 12 ≤ H) :
    ∃ P : Input (3 * 2 ^ H), Projection.GeneralPosition P ∧ Function.Injective (fun v => (P.pt v).1) ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (3 * 2 ^ H))),
        D.Represents (StandardPentagon P) →
        ((2 : ℝ)^H)^2 * (H : ℝ) / 5120 ≤ (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  obtain ⟨P,hGP,hX,hBound⟩ := exists_emptyPentagon_crossAnchor_lower_bound H
  have hPow : (2 : ℝ)^H = 128*(2 : ℝ)^(H-7) := by
    calc
      (2 : ℝ)^H = (2 : ℝ)^(7+(H-7)) := congrArg (fun t : ℕ => (2 : ℝ)^t) (by omega)
      _ = 128*(2 : ℝ)^(H-7) := by rw [pow_add]; norm_num
  have hHalf : (H : ℝ) / 2 ≤ ((H-6 : ℕ) : ℝ) := by
    have hNat : H ≤ 2*(H-6) := by omega
    have hReal : (H : ℝ) ≤ 2*((H-6 : ℕ) : ℝ) := by exact_mod_cast hNat
    linarith
  refine ⟨P,hGP,hX,fun N _ D hD => ?_⟩
  calc
    ((2 : ℝ)^H)^2 * (H : ℝ) / 5120 = (2 : ℝ)^H * ((H : ℝ)/2 * ((2 : ℝ)^(H-7)/20)) := by
      rw [hPow]
      ring
    _ ≤ (2 : ℝ)^H * (((H-6 : ℕ) : ℝ) * ((2 : ℝ)^(H-7)/20)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHalf (by positivity)) (by positivity)
    _ ≤ _ := hBound N D hD

end
end ConvexLean.AnchorArc
