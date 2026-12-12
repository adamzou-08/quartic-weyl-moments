import MomentDef
import EquationFour
import DivisorGrowth

/-! Interpolation on the same interval and with the same normalization.
The constant is uniform down to M = 1 for each positive ε. -/

set_option autoImplicit false
open MeasureTheory Filter Finset
noncomputable section
namespace Quartic.Lift
open Assembly FourierIntegral

def I6 (M : ℕ) : ℝ := ∫ a, ‖WeylShift.F M a‖ ^ 6 ∂circle

/-- The finitely many small M are covered by the divisor maximum at N⁴. -/
theorem F_fourth_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 1 ≤ M →
      (∫ a, ‖WeylShift.F M a‖ ^ 4 ∂circle) ≤ B * (M:ℝ)^(2 + ε) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (DivisorGrowth.maxTau_pow_le 4 ε hε)
  let B : ℝ := 2 + (maxTau (N^4) : ℝ)
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro M hM
  have h1 : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have hpos := zero_lt_one.trans_le h1
  have he : (1:ℝ) ≤ (M:ℝ)^ε := Real.one_le_rpow h1 hε.le
  have ht : 1 + (maxTau (M^4) : ℝ) ≤ B * (M:ℝ)^ε := by
    by_cases h : N ≤ M
    · calc
        _ ≤ 2 * (M:ℝ)^ε := by linarith only [he, hN M h]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold B; simp) (by positivity)
    · have hsmall : maxTau (M^4) ≤ maxTau (N^4) := by
        unfold maxTau
        refine Finset.sup_le_iff.mpr fun n hn => ?_
        exact maxTau_bound (mem_Icc.mp hn).1
          ((mem_Icc.mp hn).2.trans (Nat.pow_le_pow_left (le_of_not_ge h) 4))
      have hs : (maxTau (M^4) : ℝ) ≤ (maxTau (N^4) : ℝ) := by exact_mod_cast hsmall
      exact le_trans (show 1 + (maxTau (M^4) : ℝ) ≤ B by unfold B; linarith only [hs])
        (le_mul_of_one_le_right (by unfold B; positivity) he)
  apply (F_fourth M).trans
  rw [Real.rpow_add hpos, Real.rpow_two, mul_comm ((M:ℝ)^2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

theorem sixth_from_eighth
    (h8 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      I8 M ≤ C*(M:ℝ)^((44:ℝ)/9+ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      I6 M ≤ C*(M:ℝ)^((31:ℝ)/9+ε) := by
  intro ε hε
  obtain ⟨B, hB, h4⟩ := F_fourth_uniform ε hε
  obtain ⟨C, hC, h8'⟩ := h8 ε hε
  refine ⟨Real.sqrt (B * C), by positivity, ?_⟩
  intro M hM
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have h6 : 0 ≤ I6 M := integral_nonneg (fun _ => by positivity)
  have hn : 0 ≤ I8 M := integral_nonneg (fun _ => by positivity)
  refine (pow_le_pow_iff_left₀ h6 (by positivity) (by decide : 2 ≠ 0)).mp ?_
  calc
    _ ≤ _ := sixth_sq M
    _ ≤ B * (M:ℝ)^(2 + ε) * (C * (M:ℝ)^((44:ℝ)/9 + ε)) :=
      mul_le_mul (h4 M hM) (h8' M hM) hn (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm B, ← Real.rpow_add hm, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_mul_natCast hm.le]
      congr 2
      push_cast
      ring

end Quartic.Lift
