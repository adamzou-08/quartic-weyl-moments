import FiniteMoment
import DyadicPrimes
import PrimeWeight
import ScaleLaws
import MomentLift
import Sixth

/-! The eighth and sixth moments on the full interval.
The final two statements have no project-specific symbols in their types. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Finset Filter MeasureTheory
namespace Quartic.Moment
open Lift

theorem subsequence (j : ℕ) (hj : 0 < j) :
    ∀ᶠ n : ℕ in atTop, I8 (n^(9*j)) ≤ (n:ℝ)^(44*j+100) := by
  filter_upwards [eventually_ge_atTop 18000000000, ScaleLaws.scales j hj,
    PrimeWeight.bound DyadicPrimes.lower j hj] with n hn hs hw
  obtain ⟨hn₀,hr,hk,ht,hb,hq,hm⟩ := hs
  have hp := Nat.one_le_pow j n hn₀
  have hx := scale n (n^j) j hn hp hj hr hk ht hb hq hm hw.1 hw.2
  rw [Nat.mul_comm 9 j, pow_mul, Nat.mul_comm 44 j, pow_add, pow_mul, mul_comm]
  simpa only [Nat.cast_pow] using hx

theorem all_eighth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
    I8 M ≤ C * (M:ℝ)^((44:ℝ)/9+ε) := all_M subsequence

/-- Full interval. The implicit constant depends only on ε. -/
theorem eighth_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      (∫ α in (0:ℝ)..1, ‖∑ x ∈ Icc 1 M,
          Complex.exp (Complex.ofReal (2 * Real.pi * α * (x:ℝ)^4) * Complex.I)‖^8)
        ≤ C * (M:ℝ)^((44:ℝ)/9+ε) := by
  obtain ⟨C,hC,h⟩ := all_eighth ε hε
  refine ⟨C,hC,fun M hM => ?_⟩
  rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact h M hM

/-- The corresponding sixth moment by Cauchy–Schwarz. -/
theorem sixth_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      (∫ α in (0:ℝ)..1, ‖∑ x ∈ Icc 1 M,
          Complex.exp (Complex.ofReal (2 * Real.pi * α * (x:ℝ)^4) * Complex.I)‖^6)
        ≤ C * (M:ℝ)^((31:ℝ)/9+ε) := by
  obtain ⟨C,hC,h⟩ := sixth_from_eighth all_eighth ε hε
  refine ⟨C,hC,fun M hM => ?_⟩
  rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact h M hM

end Quartic.Moment
