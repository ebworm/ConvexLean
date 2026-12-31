import ConvexLean.CutInside
import Mathlib.Tactic.Ring

/-! Compute all four auxiliary arrays from the supplied crossing arrays
    in a bottom-up traversal of the padded dyadic hierarchy. -/
namespace ConvexLean.CutSchedule.Hierarchy

open Cost (Counted)
open OrderedGraph

inductive Prepared
  | singleton
  | fork (arrays : Arrays) (left right : Prepared)

structure Result where
  inner : Inside.Internal
  cuts : Prepared

def normalize (read : ℕ → ℕ → Arrays) (base h : ℕ) : Arrays :=
  { read base h with side := 2^h }

def build (read : ℕ → ℕ → Arrays) (base : ℕ) : ℕ → Counted Result
  | 0 => ⟨⟨Inside.singleton,.singleton⟩,4⟩
  | h+1 =>
    let L := build read base h
    let R := build read (base+2^h) h
    let inside := Inside.install (normalize read base h) L.out.inner R.out.inner
    let cut := Extremes.install inside
    let merged := Inside.join cut.out L.out.inner R.out.inner
    ⟨⟨merged.out,.fork cut.out L.out.cuts R.out.cuts⟩,
      L.steps + R.steps + cut.steps + merged.steps + 16⟩

theorem build_steps (read : ℕ → ℕ → Arrays) (base h : ℕ) :
    (build read base h).steps ≤ 256 * (2^h) * (h+1) := by
  induction h generalizing base with
  | zero => exact (show 4 ≤ 256 by decide)
  | succ h ih =>
    let L := build read base h
    let R := build read (base+2^h) h
    let A := Inside.install (normalize read base h) L.out.inner R.out.inner
    let cut := Extremes.install A
    let merged := Inside.join cut.out L.out.inner R.out.inner
    have hL : L.steps ≤ 256 * (2^h) * (h+1) := ih base
    have hR : R.steps ≤ 256 * (2^h) * (h+1) := ih (base+2^h)
    have hA : cut.steps = 96*(2^h)+32 := Extremes.install_steps A
    have hM : merged.steps = 72*(2^h)+12 := Inside.join_steps _ _ _
    have hP : 0 < (2 : ℕ)^h := Nat.pow_pos (by decide)
    have hEq : 256 * (2^(h+1)) * (h+1+1) =
        2 * (256 * (2^h) * (h+1)) + 512 * (2^h) := by
      rw [Nat.pow_succ]
      ring
    change L.steps+R.steps+cut.steps+merged.steps+16 ≤ _
    rw [hEq]
    omega

inductive Certified (G : OrderedGraph ℕ) : ℕ → ℕ → Prepared → Prop
  | singleton (base) : Certified G base 0 .singleton
  | fork {base h : ℕ} {A : Arrays} {L R : Prepared} :
      A.side = 2^h → Offset.Models G base A →
      Certified G base h L → Certified G (base+2^h) h R →
      Certified G base (h+1) (.fork A L R)

theorem build_certified {G : OrderedGraph ℕ} (hX : G.Capped) (read : ℕ → ℕ → Arrays)
    (hCross : ∀ base h, Inside.Crossing G base (normalize read base h)) (base h : ℕ) :
    Inside.Models G base (2^h) (build read base h).out.inner ∧
      Certified G base h (build read base h).out.cuts := by
  induction h generalizing base with
  | zero => exact ⟨Inside.singleton_models G base,.singleton base⟩
  | succ h ih =>
    let L := (build read base h).out
    let R := (build read (base+2^h) h).out
    let inside := Inside.install (normalize read base h) L.inner R.inner
    let A := (Extremes.install inside).out
    obtain ⟨hL,hLT⟩ := ih base
    obtain ⟨hR,hRT⟩ := ih (base+2^h)
    have hM : Offset.Models G base A := Extremes.install_models (Inside.install_known (hCross base h) hL hR)
    have hC := hCross base h
    have hAX : Inside.Crossing G base A := ⟨hC.first,hC.last,hC.first_bound,hC.last_bound⟩
    have hJoin := Inside.join_models hX hAX hM hL hR
    change Inside.Models G base (2^(h+1)) (Inside.join A L.inner R.inner).out ∧
      Certified G base (h+1) (.fork A L.cuts R.cuts)
    rw [Nat.pow_succ,Nat.mul_two]
    exact ⟨hJoin,.fork rfl hM hLT hRT⟩

end ConvexLean.CutSchedule.Hierarchy
