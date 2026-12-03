import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
open Finset
open scoped BigOperators ComplexConjugate
namespace ModularFibers
variable {q : ℕ} [NeZero q]
abbrev G (q : ℕ) := ZMod q

/-- The positive-frequency character. -/
noncomputable def ch (k x : G q) : ℂ := ZMod.stdAddChar (x*k)

@[simp] theorem ch_zero (k : G q) : ch k 0 = 1 := by simp [ch]
theorem ch_add (k x y : G q) : ch k (x+y) = ch k x * ch k y := by
  simp [ch, add_mul, AddChar.map_add_eq_mul]
@[simp] theorem ch_norm (k x : G q) : ‖ch k x‖ = 1 := AddChar.norm_apply _ _
theorem ch_neg (k x : G q) : ch k (-x) = conj (ch k x) := by
  simp [ch, AddChar.map_neg_eq_conj]

theorem orthogonal (x : G q) : ∑ k, ch k x = if x = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

noncomputable def freq (A : Finset (G q)) (k : G q) : ℂ := ∑ a ∈ A, ch k (-a)
noncomputable def indicator (A : Finset (G q)) (z : G q) : ℕ := if z ∈ A then 1 else 0
noncomputable def count (A B : Finset (G q)) (z : G q) : ℕ :=
  ∑ u ∈ B, ∑ v ∈ B, indicator A (z+u-v)

theorem inversion (A : Finset (G q)) (z : G q) :
    ∑ k, freq A k * ch k z = (q : ℂ) * indicator A z := by
  simp only [freq, sum_mul, ← ch_add, sum_comm (s := univ) (t := A), orthogonal]
  simp [indicator, neg_add_eq_zero, Finset.sum_ite_eq']

theorem freq_norm_le (A : Finset (G q)) (k : G q) : ‖freq A k‖ ≤ A.card := by
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem conj_freq (A : Finset (G q)) (k : G q) :
    conj (freq A k) = ∑ a ∈ A, ch k a := by
  simp [freq, ch_neg]

theorem energy_point (B : Finset (G q)) (k : G q) :
    (∑ u ∈ B, ∑ v ∈ B, ch k (u-v)) = (‖freq B k‖ ^ 2 : ℝ) := by
  simp only [sub_eq_add_neg, ch_add, ← mul_sum, ← sum_mul, ← conj_freq]
  change conj (freq B k) * freq B k = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem parseval (B : Finset (G q)) :
    ∑ k, ‖freq B k‖ ^ 2 = (q : ℝ)*B.card := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, ← energy_point, sum_comm (s := univ) (t := B)]
  simp [orthogonal, sub_eq_zero, Finset.sum_ite_eq, mul_comm]

theorem fourier_count (A B : Finset (G q)) (z : G q) :
    (q : ℂ) * count A B z =
      ∑ k, freq A k * ch k z * (‖freq B k‖ ^ 2 : ℝ) := by
  simp only [count, Nat.cast_sum, mul_sum]
  simp_rw [← inversion, add_sub_assoc, ch_add, ← mul_assoc]
  conv_lhs => arg 2; intro u; rw [sum_comm]
  rw [sum_comm]
  simp_rw [← mul_sum, energy_point]
end ModularFibers
