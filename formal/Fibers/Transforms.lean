import Fibers.Fourier
open Finset
open scoped ComplexConjugate
namespace ModularFibers
variable {q : ℕ} [NeZero q]

noncomputable def transform (f : G q → ℂ) (k : G q) : ℂ := ∑ x, f x * ch k (-x)

theorem inversion_function (f : G q → ℂ) (z : G q) :
    ∑ k, transform f k * ch k z = (q : ℂ)*f z := by
  unfold transform
  simp only [sum_mul, mul_assoc, ← ch_add]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal]
  simp [neg_add_eq_zero, mul_ite, Finset.sum_ite_eq', mul_comm]

theorem parseval_function (f : G q → ℂ) :
    ∑ k, ‖transform f k‖^2 = (q:ℝ)*∑ x, ‖f x‖^2 := by
  have hc (k : G q) : conj (transform f k) = ∑ x, conj (f x)*ch k x := by simp [transform, ch_neg]
  have hnorm (x : ℂ) : ((‖x‖^2 : ℝ):ℂ) = x*conj x := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [hnorm]
  calc ∑ k, transform f k * conj (transform f k) =
         ∑ k, ∑ x, conj (f x)*(transform f k*ch k x) := by
           simp_rw [hc,mul_sum]
           apply sum_congr rfl; intro k _
           apply sum_congr rfl; intro x _; ring
       _ = ∑ x, conj (f x)*((q:ℂ)*f x) := by
           rw [sum_comm]
           simp_rw [← mul_sum,inversion_function]
       _ = _ := by
           rw [mul_sum]; push_cast
           apply sum_congr rfl; intro x _; ring

end ModularFibers
