import ConvexLean.VisibleReplay
import ConvexLean.CutCoordinates

/-! Transport the actual local suffix counts through offset arrays and
    the padded graph to the finite terrain. -/

namespace ConvexLean.CutSchedule.VisibleOffset

open OrderedGraph DyadicCuts VisibleArrays

theorem liveKeys_mem {A : Arrays} {G : OrderedGraph ℕ} {base : ℕ} (hX : G.Capped)
    (hA : Offset.Models G base A) (hG : ∀ y x, y < A.side → A.g y = some x → x < A.side)
    (first : ℕ → ℕ) {y x : ℕ} (hy : y < A.side) :
    x ∈ liveKeys A first y ↔ x < A.side ∧ first y ≤ x ∧ G.edge (base+x) (base+A.side+y) := by
  rw [mem_liveKeys]
  constructor
  · rintro ⟨hx,hLo,⟨f,hf,hFirst⟩,g,hLast,hg⟩
    exact ⟨hx,hLo,(Offset.edge_iff hA hX hx hy (hf.trans_lt hy) (hG y g hy hLast) hFirst hLast).mpr ⟨hf,hg⟩⟩
  · rintro ⟨hx,hLo,hE⟩
    obtain ⟨f,_,hf,hfy⟩ := Offset.first_compiles hA hx hy hE
    obtain ⟨g,_,hg,hxg⟩ := Offset.last_compiles hA hx hy hE
    exact ⟨hx,hLo,⟨f,hfy,hf⟩,g,hg,hxg⟩

def localFirst {n H : ℕ} (i : CutIndex H) (first : Fin n → Fin n) (y : ℕ) : ℕ :=
  if h : base i + side i + y < n then (first ⟨base i + side i + y,h⟩).val - base i else side i

theorem liveKeys_card {n H : ℕ} {A : Arrays} (G : OrderedGraph (Fin n)) (hX : G.Capped)
    (i : CutIndex H) (hSide : A.side = side i) (hA : Offset.Models G.padNat (base i) A)
    (hG : ∀ y x, y < A.side → A.g y = some x → x < A.side) (first : Fin n → Fin n)
    (y : Fin n) (hy : y ∈ (cut i).right) :
    (liveKeys A (localFirst i first) (y.val - (base i + side i))).card =
      (G.suffixContribution cut i (first y) y).card := by
  classical
  let baseY := base i + side i
  let y' := y.val - baseY
  have hyGlobal := (padded_right_iff i y).mpr hy
  obtain ⟨yl, hyl, heY⟩ := Offset.right_coord hyGlobal
  have he : y.val = baseY + y' := by
    change y.val = baseY + (y.val-baseY)
    change y.val = baseY + yl at heY
    omega
  have hy' : y' < A.side := by
    rw [hSide]
    change y.val - baseY < side i
    change y.val = baseY + yl at heY
    omega
  have hLo : localFirst i first y' = (first y).val - base i := by
    unfold localFirst
    change (if h : baseY + y' < n then (first ⟨baseY+y',h⟩).val - base i else side i) = _
    simp [← he, y.isLt]
  let actual := liveKeys A (localFirst i first) y'
  have hActual {x : ℕ} (hx : x ∈ actual) : base i + x < n := by
    obtain ⟨_, _,hE⟩ := (liveKeys_mem (padNat_capped hX) hA hG _ hy').mp hx
    exact hE.1
  let lift : {x : ℕ // x ∈ actual} → Fin n := fun x => ⟨base i+x.val,hActual x.property⟩
  have hInj : Function.Injective lift := by
    intro x z h
    apply Subtype.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)
  let map : {x : ℕ // x ∈ actual} ↪ Fin n := ⟨lift,hInj⟩
  have hImage : actual.attach.map map = G.suffixContribution cut i (first y) y := by
    ext x
    rw [Finset.mem_map, G.suffixContribution_spec cut hX]
    constructor
    · rintro ⟨x',_,rfl⟩
      obtain ⟨hx,hf,hE⟩ := (liveKeys_mem (padNat_capped hX) hA hG _ hy').mp x'.property
      have hL : (map x').val ∈ (Offset.cut (base i) (side i)).left :=
        Offset.left_mem.mpr (hSide ▸ hx)
      have hEdge : G.padNat.edge (map x').val y.val := by
        change G.padNat.edge (base i+x'.val) y.val
        rw [he]
        simpa only [hSide] using hE
      refine ⟨hy,(padded_left_iff i _).mp hL,?_,(padNat_edge G).mp hEdge⟩
      rw [hLo] at hf
      change (first y).val ≤ base i + x'.val
      omega
    · rintro ⟨_,hx,hLo',hE⟩
      obtain ⟨xl,hxl,hxv⟩ := Offset.left_coord ((padded_left_iff i x).mpr hx)
      have hMem : xl ∈ actual := by
        apply (liveKeys_mem (padNat_capped hX) hA hG _ hy').mpr
        refine ⟨hSide.symm ▸ hxl, ?_, ?_⟩
        · rw [hLo]
          change (first y).val ≤ x.val at hLo'
          omega
        · have hh := (padNat_edge G).mpr hE
          rw [hxv, he] at hh
          simpa only [hSide] using hh
      exact ⟨⟨xl,hMem⟩,Finset.mem_attach _ _,Fin.ext hxv.symm⟩
  have hCard := congrArg Finset.card hImage
  simpa [actual] using hCard

end ConvexLean.CutSchedule.VisibleOffset
