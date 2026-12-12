import ShiftIntegral
import FourthDiff
import Mathlib.MeasureTheory.Function.L2Space

/-! Full-interval reduction with explicit losses. The two costs keep
the harmonic sum W and the largest divisor count T visible. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
namespace Quartic.FourierIntegral
open Quartic.WeylShift Quartic.Assembly Quartic.ShiftSupport

theorem tauCap_eq (M : ℕ) : tauCap M = maxTau (M^4) := by
  unfold tauCap maxTau
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun n hn => ?_
    by_cases h : n = 0
    · simp [h]
    exact maxTau_bound (Nat.pos_of_ne_zero h) (Nat.lt_succ_iff.mp (mem_range.mp hn))
  · refine Finset.sup_le_iff.mpr fun n hn => ?_
    exact le_sup (f := fun n : ℕ => n.divisors.card)
      (mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2))

theorem F_fourth (M : ℕ) :
    (∫ a, ‖F M a‖ ^ 4 ∂circle) ≤ (1+(maxTau (M^4):ℝ))*(M:ℝ)^2 := by
  have hc := FourthDiff.fourth_energy M (Icc 1 M) (fun x hx => (mem_Icc.mp hx).2)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have he : (∫ a, ‖F M a‖ ^ 4 ∂circle) =
      (FourthDiff.energy (Icc 1 M) FourthDiff.fourth : ℝ) := by
    simpa only [F, FourthDiff.energy, FourthDiff.fourth, Int.cast_pow, Int.cast_natCast]
      using fourth (Icc 1 M) FourthDiff.fourth
  rw [he]
  exact_mod_cast hc

/-- The finite form of (4), including the real integral, centering and
the fourth moment of F. No assumption about the number of primes is used. -/
theorem equation_four {M L : ℕ} {P : Finset ℕ} {W : ℝ}
    (hL : 0 < L) (hP : P ⊆ Icc L (2 * L))
    (hW : W = ∑ p ∈ P, (1 : ℝ) / p) (hpos : 0 < W) (hML : L^9 ≤ M) :
    (∫ a, ‖F M a‖ ^ 8 ∂circle) ≤
      2*(32/W^2)*(1+(maxTau (M^4):ℝ))*(1+2*(maxTau (M^4):ℝ))*((M/L:ℕ):ℝ)*(M:ℝ)^4 +
      (32/W^2)^2*(maxTau (M^4):ℝ)*((M/L:ℕ):ℝ)^2*H M L P := by
  have hR : L^2 ≤ M/L := by
    rw [Nat.le_div_iff_mul_le hL, ← pow_succ]
    exact (Nat.pow_le_pow_right hL (by decide : 3 ≤ 9)).trans hML
  simpa only [tauCap_eq] using actual_four hL hP hW hpos hR (F_fourth M)

/-- Cauchy–Schwarz for the genuine sixth moment on the same period. -/
theorem sixth_sq (M : ℕ) :
    (∫ a, ‖F M a‖ ^ 6 ∂circle)^2 ≤
      (∫ a, ‖F M a‖ ^ 4 ∂circle) * (∫ a, ‖F M a‖ ^ 8 ∂circle) := by
  have hm (k : ℕ) : MemLp (fun a => ‖F M a‖ ^ k) (ENNReal.ofReal 2) circle := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq (F_integrable M k).aestronglyMeasurable).mpr
      (on_circle (by fun_prop))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x => by dsimp; positivity))
    (Filter.Eventually.of_forall (fun x => by dsimp; positivity)) (hm 2) (hm 4)
  simp only [Real.rpow_two, ← pow_add, ← pow_mul, ← Real.sqrt_eq_rpow] at h
  have hn (k : ℕ) : 0 ≤ (∫ a, ‖F M a‖ ^ k ∂circle) :=
    integral_nonneg (fun _ => by positivity)
  have hs := pow_le_pow_left₀ (hn 6) h 2
  rw [mul_pow, Real.sq_sqrt (hn 4), Real.sq_sqrt (hn 8)] at hs
  exact hs

end Quartic.FourierIntegral
