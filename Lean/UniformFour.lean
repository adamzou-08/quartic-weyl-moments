import EquationFour
import DyadicPrimes
import DivisorGrowth
import FiniteMoment

/-! Uniform asymptotic version of (4). No estimate for H enters here.
The constants are independent of the dyadic interval [P, 2P]. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Filter Finset
noncomputable section
namespace Quartic.Moment
open Assembly FourierIntegral Lift

/-- Uniform reciprocal prime weight cost. The logarithm of M bounds that
of P, so the same constant works for all 32768 ≤ P ≤ M. -/
private theorem harmonic_uniform (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ M P : ℕ, 32768 ≤ P → P ≤ M →
      0 < mass P ∧ 32 / (mass P)^2 ≤ A * (M:ℝ)^δ := by
  let c := Real.log 4 / 24
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let e := δ / 2
  have he : 0 < e := half_pos hδ
  refine ⟨32 / (c * e)^2, by positivity, ?_⟩
  intro M P hp hpm
  have h1 : 1 ≤ (P:ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have h0 := zero_lt_one.trans_le h1
  have hw : c ≤ Real.log (P:ℝ) * mass P := DyadicPrimes.explicit P hp
  have hw' : 0 < mass P :=
    pos_of_mul_pos_right (hc.trans_le hw) (Real.log_nonneg h1)
  have hl : Real.log (P:ℝ) * e ≤ (M:ℝ)^e := by
    rw [← le_div_iff₀ he]
    exact (Real.log_le_log h0 (Nat.cast_le.mpr hpm)).trans
      (Real.log_le_rpow_div (Nat.cast_nonneg _) he)
  have hs : c * e ≤ (M:ℝ)^e * mass P := by
    calc
      _ ≤ Real.log (P:ℝ) * mass P * e := mul_le_mul_of_nonneg_right hw he.le
      _ = Real.log (P:ℝ) * e * mass P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hw'.le
  refine ⟨hw', ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hw'), div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ 32 * ((M:ℝ)^e * mass P)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by norm_num)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        show e * ((2:ℕ):ℝ) = δ by unfold e; push_cast; ring, mul_assoc]

private theorem tau_uniform (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ M : ℕ, 1 ≤ M →
      (maxTau (M^4) : ℝ) ≤ B * (M:ℝ)^δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (DivisorGrowth.maxTau_pow_le 4 δ hδ)
  let B : ℝ := 1 + (maxTau (N^4) : ℝ)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B, hB, ?_⟩
  intro M hm
  by_cases hl : N ≤ M
  · exact (hN M hl).trans (le_mul_of_one_le_left (by positivity) hB)
  have hle : maxTau (M^4) ≤ maxTau (N^4) := by
    unfold maxTau
    refine Finset.sup_le_iff.mpr fun n hn => ?_
    exact maxTau_bound (mem_Icc.mp hn).1
      ((mem_Icc.mp hn).2.trans (Nat.pow_le_pow_left (le_of_not_ge hl) 4))
  exact ((Nat.cast_le.mpr hle).trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_mul_of_one_le_right (zero_le_one.trans hB)
      (Real.one_le_rpow (by exact_mod_cast hm) hδ.le))

/-- Formula (4) with its quantifiers and a completely explicit lower
threshold on P. The remaining quantity H is the sum of fourth moments. -/
theorem uniform_four :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ M P : ℕ, 32768 ≤ P → P^9 ≤ M →
      I8 M ≤ K*(M:ℝ)^ε * (((M/P:ℕ):ℝ)*(M:ℝ)^4 + ((M/P:ℕ):ℝ)^2 * H M P (primes P)) := by
  intro ε hε
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA,h₁⟩ := harmonic_uniform δ hδ
  obtain ⟨B,hB,h₂⟩ := tau_uniform δ hδ
  let C := A+B
  have hC : 1 ≤ C := hB.trans (le_add_of_nonneg_left hA.le)
  have hC' := zero_lt_one.trans_le hC
  refine ⟨12*C^3, by positivity, ?_⟩
  intro M P hp hm
  have hp' : 1 ≤ P := by omega
  have hpm := (Nat.le_self_pow (by decide : 9 ≠ 0) P).trans hm
  have hm' := hp'.trans hpm
  obtain ⟨hw,hq⟩ := h₁ M P hp hpm
  let U := C * (M:ℝ)^δ
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow (by exact_mod_cast hm') hδ.le)
  have hu' := zero_lt_one.trans_le hu
  have hw' : 32/(mass P)^2 ≤ U :=
    hq.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hB))
      (by positivity))
  have ht : (maxTau (M^4) : ℝ) ≤ U :=
    (h₂ M hm').trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
      (by positivity))
  have ht₁ : 1 + (maxTau (M^4) : ℝ) ≤ 2*U := by linarith
  have ht₂ : 1 + 2*(maxTau (M^4) : ℝ) ≤ 3*U := by linarith
  have hH : 0 ≤ H M P (primes P) :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hu₃ : 12 * U^3 = 12*C^3*(M:ℝ)^ε := by
    unfold U
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show δ * ((3:ℕ):ℝ) = ε by unfold δ; push_cast; ring, mul_assoc]
  refine (equation_four (M := M) (P := primes P) hp' (filter_subset _ _) rfl hw hm).trans ?_
  rw [← hu₃]
  calc
    _ ≤ 2*U*(2*U)*(3*U)*((M/P:ℕ):ℝ)*(M:ℝ)^4 +
          U^2*U*((M/P:ℕ):ℝ)^2*H M P (primes P) := by
      unfold mass at hw'
      gcongr
    _ = 12*U^3*(((M/P:ℕ):ℝ)*(M:ℝ)^4) +
          U^3*(((M/P:ℕ):ℝ)^2*H M P (primes P)) := by ring
    _ ≤ _ := by
      rw [mul_add (12*U^3)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity))

end Quartic.Moment
