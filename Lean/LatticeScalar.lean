import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! A scalar estimate for reduced integral Gram data in rank three. -/
set_option autoImplicit false

namespace Quartic.LatticeReduce

private lemma four_sq {x y : ℤ} (h : |2*x| ≤ y) : 4*x^2 ≤ y^2 := by
  rcases abs_le.mp h with ⟨hl, hu⟩
  have hp := mul_nonneg (show 0 ≤ y + 2*x by omega) (show 0 ≤ y - 2*x by omega)
  linarith only [hp]

/-- The product of the three diagonal entries is at most eight times
the determinant under the displayed size and minimum conditions. -/
theorem scalar (a b c d e f D : ℤ) (ha : 0 < a) (hA : 0 < a*b-d^2)
    (hd : 0 < D) (hdet : a*D = (a*b-d^2)*(a*c-e^2) - (a*f-d*e)^2)
    (hab : a ≤ b) (hAC : a*b-d^2 ≤ a*c-e^2)
    (hd' : |2*d| ≤ a) (he : |2*e| ≤ a) (hf : |2*(a*f-d*e)| ≤ a*b-d^2) :
    a*b*c ≤ 8*D := by
  have hab' := mul_le_mul_of_nonneg_left hab ha.le
  have h₁ : a*b ≤ 2*(a*b-d^2) := by
    linarith only [hab', four_sq hd', sq_nonneg d]
  have h₂ : a*c ≤ 2*(a*c-e^2) := by
    linarith only [hab', h₁, hAC, four_sq he, sq_nonneg e]
  have hac : 0 ≤ a*c := by linarith only [hA, hAC, sq_nonneg e]
  have hprod := mul_le_mul h₁ h₂ hac (show 0 ≤ 2*(a*b-d^2) by omega)
  have hs := mul_le_mul_of_nonneg_left hAC hA.le
  have h₃ : 3*((a*b-d^2)*(a*c-e^2)) ≤ 4*(a*D) := by
    linarith only [four_sq hf, hs, hdet]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hprod, h₃, mul_pos ha hd]

end Quartic.LatticeReduce
