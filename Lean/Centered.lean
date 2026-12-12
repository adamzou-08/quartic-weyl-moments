import ShiftSupport
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-! Concrete frequency form of centered Cauchy–Schwarz for the quartic shifts.
No hypothesis on the support or the size of a divisor fibre is required. -/
set_option autoImplicit false
open Finset
namespace Quartic.ShiftSupport

theorem freq_bounds {M g : ℕ} {P : Finset ℕ} {u : ℕ × ℕ} (h : u ∈ terms M g P) :
    0 ≤ freq g u ∧ freq g u ≤ (M : ℤ)^4 := by
  have hle : (u.2 : ℤ) + (g : ℤ)*u.1 ≤ (M : ℤ) := by
    exact_mod_cast (mem_filter.mp h).2.2
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (by positivity : (0 : ℤ) ≤ (g : ℤ)*u.1)) _)
  · exact (sub_le_self _ (by positivity : (0 : ℤ) ≤ (u.2 : ℤ)^4)).trans
      (pow_le_pow_left₀ (by positivity) hle _)

theorem coeff_outside (M g : ℕ) (P : Finset ℕ) (n : ℤ) (h : M^4 < n.natAbs) :
    coeff M g P n = 0 := by
  unfold coeff
  refine sum_eq_zero fun u hu => card_filter_eq_zero_iff.mpr ?_
  intro v hv he
  apply not_le.mpr h
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [Int.natCast_natAbs, Nat.cast_pow, ← he, abs_le]
  obtain ⟨hu₀,hu₁⟩ := freq_bounds hu
  obtain ⟨hv₀,hv₁⟩ := freq_bounds hv
  constructor <;> linarith

theorem centered (M : ℕ) (P G : Finset ℕ) (A : Finset ℤ) :
    ∑ n ∈ A.erase 0, (∑ g ∈ G, (coeff M g P n : ℝ)) ^ 2 ≤
    (tauCap M : ℝ) * ∑ g ∈ G, ∑ n ∈ A.erase 0, (coeff M g P n : ℝ)^2 := by
  rw [sum_comm (s := G), mul_sum]
  refine sum_le_sum ?_
  intro n hn
  by_cases ho : M^4 < n.natAbs
  · simp [coeff_outside M _ P n ho]
  have ht : n.natAbs.divisors.card ≤ tauCap M := by
    exact le_sup (f := fun a : ℕ => a.divisors.card)
      (mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt ho)))
  let u := G.filter (fun g => coeff M g P n ≠ 0)
  have hu : u ⊆ G := filter_subset ..
  have hdiv : u ⊆ n.natAbs.divisors := by
    intro g hg
    have hd := support M g P n (mem_filter.mp hg).2
    exact Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hd,
      mt Int.natAbs_eq_zero.mp (mem_erase.mp hn).1⟩
  have hcard : (u.card : ℝ) ≤ (tauCap M : ℝ) := by
    exact_mod_cast (card_le_card hdiv).trans ht
  have he : ∑ g ∈ u, (coeff M g P n : ℝ) = ∑ g ∈ G, (coeff M g P n : ℝ) := by
    apply sum_subset hu
    intro g hg hgu
    have hc : coeff M g P n = 0 := by
      by_contra hne
      exact hgu (mem_filter.mpr ⟨hg,hne⟩)
    simp [hc]
  rw [← he]
  refine (sq_sum_le_card_mul_sum_sq (s := u) (f := fun g => (coeff M g P n : ℝ))).trans ?_
  exact mul_le_mul hcard
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

end Quartic.ShiftSupport
