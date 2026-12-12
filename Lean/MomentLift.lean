import MomentDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Transfer from the sparse family of integer powers to every interval.
Monotonicity here comes from exact orthogonality after integrating.
Pointwise monotonicity of the absolute value of a Weyl sum is not needed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Finset Filter
namespace Quartic.Lift
open FourierIntegral WeylShift

def pairs (M : ℕ) : Finset (ℕ × ℕ) := Icc 1 M ×ˢ Icc 1 M

def pairFreq (p : ℕ × ℕ) : ℤ := (p.1 : ℤ)^4 + (p.2 : ℤ)^4

/-- The fourth moment of the paired exponential sum is exactly I8. -/
theorem eighth (M : ℕ) :
    I8 M = (((((pairs M ×ˢ pairs M) ×ˢ (pairs M ×ˢ pairs M)).filter fun p =>
      pairFreq p.1.1 + pairFreq p.1.2 = pairFreq p.2.1 + pairFreq p.2.2).card) : ℝ) := by
  rw [← FourierIntegral.fourth (pairs M) pairFreq]
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  change ‖F M a‖^8 = ‖∑ p ∈ pairs M, phase a (pairFreq p)‖^4
  rw [show 8 = 2 * 4 by rfl, pow_mul, ← norm_pow, sq (F M a)]
  unfold F pairs pairFreq
  simp_rw [sum_product, sum_mul, mul_sum, phase_add, Int.cast_add, Int.cast_pow,
    Int.cast_natCast]

theorem monotone_I8 : Monotone I8 := by
  intro M N h
  have hi : Icc 1 M ⊆ Icc 1 N := fun _ hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans h⟩
  have hp : pairs M ⊆ pairs N := product_subset_product hi hi
  have hq := product_subset_product hp hp
  rw [eighth, eighth]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product hq hq)))

/-- A monotone function bounded on large d-th powers admits a bound on
every positive integer. Adding N to the rounded root covers small M too. -/
theorem power_lift {f : ℕ → ℝ} (hf : Monotone f) {d b : ℕ} (hd : 0 < d)
    (h : ∀ᶠ n : ℕ in atTop, f (n^d) ≤ (n:ℝ)^b) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → f M ≤ C * (M:ℝ)^((b:ℝ)/d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨((N:ℝ)+2)^b, by positivity, ?_⟩
  intro M hM
  let x := (M:ℝ)^((d:ℝ)⁻¹)
  let n := N + ⌈x⌉₊
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hx : 1 ≤ x := Real.one_le_rpow hm (by positivity)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hn : N ≤ n := Nat.le_add_right _ _
  have hx₁ : x ≤ (n:ℝ) := (Nat.le_ceil x).trans
    (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hmd : M ≤ n^d := by
    have e : x^d = (M:ℝ) := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
    have le : (M:ℝ) ≤ (n:ℝ)^d := e.symm.trans_le (pow_le_pow_left₀ hx₀ hx₁ _)
    exact_mod_cast le
  have hn' : (n:ℝ) ≤ ((N:ℝ)+2)*x := by
    unfold n
    rw [Nat.cast_add]
    have hnx := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) hx
    linarith only [hnx, hx, Nat.ceil_lt_add_one hx₀]
  calc
    f M ≤ f (n^d) := hf hmd
    _ ≤ (n:ℝ)^b := hN n hn
    _ ≤ (((N:ℝ)+2)*x)^b := pow_le_pow_left₀ (by positivity) hn' _
    _ = _ := by
      rw [mul_pow, div_eq_mul_inv, mul_comm (b:ℝ), Real.rpow_mul_natCast (by positivity)]

/-- One may choose different thresholds for each j. The final constant
is independent of M and absorbs all small positive intervals. -/
theorem all_M (h : ∀ j : ℕ, 0 < j → ∀ᶠ n : ℕ in atTop,
    I8 (n^(9*j)) ≤ (n:ℝ)^(44*j+100)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      I8 M ≤ C * (M:ℝ)^((44:ℝ)/9+ε) := by
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt ((100:ℝ)/(9*ε))
  have hj₀ : 0 < j := by
    exact_mod_cast lt_trans (by positivity : (0:ℝ) < 100/(9*ε)) hj
  have he : ((44*j+100:ℕ):ℝ) / ((9*j:ℕ):ℝ) ≤ (44:ℝ)/9+ε := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [(div_lt_iff₀ (by positivity : (0:ℝ) < 9*ε)).mp hj]
  obtain ⟨C,hC,hb⟩ := power_lift monotone_I8 (d := 9*j) (b := 44*j+100)
    (by positivity) (h j hj₀)
  refine ⟨C,hC,?_⟩
  intro M hM
  exact (hb _ hM).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) he) hC.le)

end Quartic.Lift
