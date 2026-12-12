import WeylShift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Prod

/-! Orthogonality on one real period and exact fourth moments.
All finite sums may have repeated integer frequencies. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace Quartic.FourierIntegral
open Quartic.WeylShift

def circle : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

theorem on_circle {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h : Continuous f) : Integrable f circle := h.integrableOn_Ioc

@[fun_prop]
theorem continuous_phase (x : ℝ) : Continuous (fun a => phase a x) := by
  unfold phase
  fun_prop

theorem integral_phase (n : ℤ) :
    (∫ a, phase a n ∂circle) = if n = 0 then 1 else 0 := by
  unfold circle
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  by_cases hn : n = 0
  · simp [hn, phase]
  rw [ite_eq_right hn]
  let c : ℂ := n * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hn)
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have h (a : ℝ) : phase a n = Complex.exp (c * a) := by
    unfold phase c
    push_cast
    congr 1
    ring
  simp_rw [h]
  rw [integral_exp_mul_complex hc]
  simp [c, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_add (a x y : ℝ) :
    phase a x * phase a y = phase a (x + y) := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

variable {ι : Type*}

theorem expand_sq (a : ℝ) (S : Finset ι) (f : ι → ℤ) (w : ι → ℝ) :
    ((‖∑ x ∈ S, (w x : ℂ) * phase a (f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, ((w x * w y : ℝ) : ℂ) * phase a ((f x - f y : ℤ) : ℝ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, Int.cast_sub, ← phase_diff, Complex.ofReal_mul]
  ring

theorem cross (S : Finset ι) (f : ι → ℤ) (w : ι → ℝ) :
    (∫ a, ‖∑ x ∈ S, (w x : ℂ) * phase a (f x)‖ ^ 2 ∂circle) =
      ∑ x ∈ S, ∑ y ∈ S, if f x = f y then w x * w y else 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [expand_sq]
  rw [integral_finsetSum S (by intros; apply on_circle; fun_prop)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum S (by intros; apply on_circle; fun_prop), Complex.ofReal_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_phase]
  simp only [sub_eq_zero]
  split <;> simp

theorem parseval (A : Finset ℤ) (c : ℤ → ℝ) :
    (∫ a, ‖∑ n ∈ A, (c n : ℂ) * phase a n‖^2 ∂circle) = ∑ n ∈ A, (c n)^2 := by
  rw [cross A (fun n => n) c]
  refine sum_congr rfl fun n hn => ?_
  simp [hn, sq]

theorem square (S : Finset ι) (f : ι → ℤ) :
    (∫ a, ‖∑ x ∈ S, phase a (f x)‖ ^ 2 ∂circle) =
      (((S ×ˢ S).filter fun p => f p.1 = f p.2).card : ℝ) := by
  rw [card_filter, sum_product]
  simpa only [Complex.ofReal_one, one_mul, Nat.cast_sum, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero] using cross S f (fun _ => 1)

theorem fourth (S : Finset ι) (f : ι → ℤ) :
    (∫ a, ‖∑ x ∈ S, phase a (f x)‖ ^ 4 ∂circle) =
      ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun p =>
        f p.1.1 + f p.1.2 = f p.2.1 + f p.2.2).card : ℝ) := by
  rw [← square (S ×ˢ S) (fun p => f p.1 + f p.2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [show 4 = 2 * 2 by rfl, pow_mul, ← norm_pow, sq (∑ x ∈ S, phase a (f x))]
  simp_rw [sum_product, sum_mul, mul_sum, phase_add, Int.cast_add]


theorem expansion (a : ℝ) (S : Finset ι) (f : ι → ℤ) (A : Finset ℤ)
    (ha : ∀ x ∈ S, ∀ y ∈ S, f x - f y ∈ A) :
    ((‖∑ x ∈ S, phase a (f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ A, (((∑ x ∈ S, (S.filter fun y => f x - f y = n).card : ℕ) : ℝ) : ℂ) *
        phase a n := by
  have h := expand_sq a S f (fun _ => 1)
  simp only [one_mul, Complex.ofReal_one] at h
  rw [h]
  simp only [Nat.cast_sum, Complex.ofReal_sum, sum_mul]
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_fiberwise_of_maps_to (ha x hx) (fun y => phase a ((f x - f y : ℤ) : ℝ))]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = ∑ _y ∈ S.filter (fun y => f x - f y = n), phase a n := by
      exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    _ = _ := by simp

theorem fourth_diffs (S : Finset ι) (f : ι → ℤ) (A : Finset ℤ)
    (ha : ∀ x ∈ S, ∀ y ∈ S, f x - f y ∈ A) :
    (∫ a, ‖∑ x ∈ S, phase a (f x)‖ ^ 4 ∂circle) =
      ∑ n ∈ A, ((∑ x ∈ S, (S.filter fun y => f x - f y = n).card : ℕ) : ℝ)^2 := by
  rw [← parseval A (fun n => ((∑ x ∈ S, (S.filter fun y => f x - f y = n).card : ℕ) : ℝ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [← expansion a S f A ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    ← pow_mul]

end Quartic.FourierIntegral
