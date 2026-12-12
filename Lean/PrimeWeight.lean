import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer of a dyadic prime reciprocal lower bound to the finite
prime-averaging cost on the parametrized scales P = n^j. -/
set_option autoImplicit false
open Filter Finset
namespace Quartic.PrimeWeight

theorem logCost (c : ℝ) (hc : 0 < c) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, 32 * (Real.log ((n^j : ℕ) : ℝ))^2 ≤ c^2 * n := by
  have h := ((Real.isLittleO_pow_log_id_atTop (n := 2)).const_mul_left
    (32 * (j:ℝ)^2)).def (sq_pos_of_pos hc)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with n hn
  change ‖32 * (j:ℝ)^2 * (Real.log (n:ℝ))^2‖ ≤ c^2 * ‖(n:ℝ)‖ at hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  rw [Nat.cast_pow, Real.log_pow, mul_pow, ← mul_assoc]
  exact hn

theorem bound (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop,
    c ≤ Real.log (P:ℝ) * (∑ p ∈ (Finset.Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p))
    (j : ℕ) (hj : 0 < j) :
    ∀ᶠ n : ℕ in atTop,
      let P := n^j
      let W := ∑ p ∈ (Finset.Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p
      0 < W ∧ 32/W^2 ≤ (n:ℝ) := by
  obtain ⟨c,hc,hw⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1, logCost c hc j] with n hn hn₁ hl
  let P := n^j
  let W := ∑ p ∈ (Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p
  have hp : 1 ≤ P := hn₁.trans (Nat.le_self_pow hj.ne' n)
  have hw' : c ≤ Real.log (P:ℝ) * W := hN P (hn.trans (Nat.le_self_pow hj.ne' n))
  have hW : 0 < W :=
    pos_of_mul_pos_right (hc.trans_le hw') (Real.log_nonneg (by exact_mod_cast hp))
  change 0 < W ∧ 32/W^2 ≤ (n:ℝ)
  refine ⟨hW, (div_le_iff₀ (sq_pos_of_pos hW)).mpr ?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hc)
  calc
    32*c^2 ≤ 32 * (Real.log (P:ℝ) * W)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hw' _) (by norm_num)
    _ = 32 * (Real.log (P:ℝ))^2 * W^2 := by ring
    _ ≤ c^2 * (n:ℝ) * W^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg W)
    _ = _ := by ring

end Quartic.PrimeWeight
