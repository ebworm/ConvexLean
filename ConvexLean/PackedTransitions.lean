import ConvexLean.PackedCounts
import ConvexLean.Scan
import Mathlib.Basic.Real.Basic

/-! The equal-direction update in Lemma 8.3 with frozen source values.
The coefficient table indexes vertices, starting marks and walk lengths.
The packed update uses the same edge list and one multiplication by the
length radix for each edge. -/

namespace ConvexLean.PackedCounts

variable {V : Type} [DecidableEq V]

abbrev CountTable (V : Type) := V → Nat → Nat → Nat

def encodeTable (base marks top : Nat) (counts : CountTable V) : V → Nat :=
  fun v => pack (base ^ (top + 1)) (fun i => pack base (counts v i) (top + 1)) marks

def countRelax (src dst : CountTable V) (e : Scan.Edge V) : CountTable V :=
  fun v i length => if v = e.2 then
    dst v i length + (if length = 0 then 0 else src e.1 i (length - 1))
  else dst v i length

def packedRelax {A : Type} [Add A] [Mul A] (base : A) (src dst : V → A) (e : Scan.Edge V) :
    V → A :=
  fun v => if v = e.2 then dst v + base * src e.1 else dst v

theorem encode_relax (base marks top : Nat) (src dst : CountTable V) (e : Scan.Edge V)
    (htop : ∀ i < marks, src e.1 i top = 0) :
    encodeTable base marks top (countRelax src dst e) =
      packedRelax base (encodeTable base marks top src) (encodeTable base marks top dst) e := by
  funext v
  by_cases hv : v = e.2
  · have hrow (i : Nat) : countRelax src dst e v i =
        fun length => dst v i length + (if length = 0 then 0 else src e.1 i (length - 1)) := by
      funext length
      simp [countRelax, hv]
    simp only [encodeTable, packedRelax, hrow, ite_eq_left hv, pack_add,
      pack_length_shift base top marks (src e.1) htop]
  · have hrow (i : Nat) : countRelax src dst e v i = dst v i := by
      funext length
      simp [countRelax, hv]
    simp only [encodeTable, packedRelax, hrow, ite_eq_right hv]

def countBlock (src : CountTable V) : List (Scan.Edge V) → CountTable V
  | [] => src
  | e :: es => countRelax src (countBlock src es) e

def packedBlock {A : Type} [Add A] [Mul A] (base : A) (src : V → A) :
    List (Scan.Edge V) → V → A
  | [] => src
  | e :: es => packedRelax base src (packedBlock base src es) e

theorem encode_block (base marks top : Nat) (src : CountTable V) (es : List (Scan.Edge V))
    (htop : ∀ v i, i < marks → src v i top = 0) :
    encodeTable base marks top (countBlock src es) = packedBlock base (encodeTable base marks top src) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [countBlock, encode_relax base marks top src _ e (htop e.1), ih]
    rfl

noncomputable section

theorem packedBlock_cast (base : Nat) (src : V → Nat) (es : List (Scan.Edge V)) (v : V) :
    packedBlock (base : ℝ) (fun u => (src u : ℝ)) es v =
      (packedBlock base src es v : Nat) := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    by_cases h : v = e.2 <;>
      simp [packedBlock, packedRelax, h, ih]

theorem field_block_spec (base marks top : Nat) (src : CountTable V) (es : List (Scan.Edge V))
    (htop : ∀ v i, i < marks → src v i top = 0) (v : V) :
    packedBlock (base : ℝ) (fun u => (encodeTable base marks top src u : ℝ)) es v =
      (encodeTable base marks top (countBlock src es) v : Nat) := by
  rw [packedBlock_cast, encode_block base marks top src es htop]

end

end ConvexLean.PackedCounts
