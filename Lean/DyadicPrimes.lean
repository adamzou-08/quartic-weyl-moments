/-
The central binomial coefficient estimate adapts the argument of
Mathlib.NumberTheory.Bertrand (Patrick Stevens and Bolton Bailey).
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An effective lower bound for the sum of reciprocals of primes in [P, 2P]. -/
set_option autoImplicit false
open Finset
namespace Quartic.DyadicPrimes

/-- Retain all primes in the dyadic interval when bounding the central binomial
coefficient. A factor of at most 2n for each of these primes suffices. -/
private theorem binomial (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^((2*n).sqrt) * 4^(2*n/3) *
      (2*n)^((Icc n (2*n)).filter Nat.Prime).card := by
  let S := (range (2*n/3+1)).filter Nat.Prime
  let T := (Icc n (2*n)).filter Nat.Prime
  let f := fun p => p ^ n.centralBinom.factorization p
  have hd : Disjoint S T := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have := mem_range.mp (mem_filter.mp hp).1
    have := (mem_Icc.mp (mem_filter.mp hq).1).1
    omega
  have hprod : (∏ p ∈ S ∪ T, f p) = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    apply prod_subset
    · intro p hp
      simp only [S, T, mem_union, mem_filter, mem_range, mem_Icc] at hp
      exact mem_range.mpr (by omega)
    intro p hp hno
    have hp' := mem_range.mp hp
    dsimp only [f]
    by_cases hprim : Nat.Prime p
    · have h₁ : ¬ p < 2*n/3+1 :=
        fun h => hno (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr h, hprim⟩)))
      have h₂ : ¬ n ≤ p := fun h =>
        hno (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨h, by omega⟩, hprim⟩)))
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn
        (show p ≤ n by omega) (by omega), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hprim, pow_zero]
  have hfactor (p : ℕ) : f p ≤ 2*n :=
    Nat.pow_factorization_choose_le (by omega)
  have hT : (∏ p ∈ T, f p) ≤ (2*n)^T.card := by
    simpa only [prod_const] using Finset.prod_le_prod (s := T) fun p _ => hfactor p
  rw [prod_union hd] at hprod
  refine hprod.ge.trans (Nat.mul_le_mul ?_ hT)
  rw [← prod_filter_mul_prod_filter_not S (· ≤ (2*n).sqrt)]
  apply Nat.mul_le_mul
  · refine (Finset.prod_le_prod fun p _ => hfactor p).trans ?_
    rw [prod_const]
    apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
    calc
      _ ≤ (Icc 1 (2*n).sqrt).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hs,hp'⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.one_lt.le, hp'⟩
      _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hs,hp'⟩ := mem_filter.mp hp
      refine (pow_right_mono₀ (mem_filter.mp hs).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp'))
    exact prod_le_prod_of_subset_of_one_le (filter_subset _ _)
      fun p hp _ => (mem_filter.mp hp).2.one_lt.le

open Real

/-- Rescaling the analytic inequality from Bertrand's postulate leaves a
positive proportion of the exponent available for the dyadic interval. -/
private theorem error_bound {x : ℝ} (hx : 32768 ≤ x) :
    log x + √(2*x) * log (2*x) ≤ x / 6 * log 4 := by
  have hpos : 0 < x := by linarith
  have ha : 512 ≤ x / 64 := by linarith
  have hb := Real.log_le_log (by positivity) (Bertrand.real_main_inequality ha)
  rw [log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_rpow (by positivity), log_rpow (by positivity)] at hb
  have hs : √(2*x) = 8 * √(2*(x/64)) := by
    apply (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [mul_mul_mul_comm, mul_self_sqrt (by positivity)]
    ring
  have hl : log (2*x) ≤ 2*log (2*(x/64)) := by
    have hh : 2*x ≤ (2*(x/64))^2 := by nlinarith
    have hlog := log_le_log (by positivity) hh
    rw [log_pow, Nat.cast_ofNat] at hlog
    exact hlog
  have hxlog : log x ≤ √(2*x) * log (2*x) := by
    apply (log_le_log hpos (by linarith : x ≤ 2*x)).trans
    exact le_mul_of_one_le_left (log_nonneg (by linarith)) (one_le_sqrt.mpr (by linarith))
  have hmul := mul_le_mul_of_nonneg_left hl (sqrt_nonneg (2*x))
  rw [hs] at hxlog hmul ⊢
  linarith only [hb, log_nonneg (by linarith : 1 ≤ x/64), hxlog, hmul]

/-- A lower bound on the number of primes in [P, 2P], with the logarithm
on the left to avoid dividing by it. -/
theorem count (P : ℕ) (hP : 32768 ≤ P) :
    P / 6 * log 4 ≤ (((Icc P (2*P)).filter Nat.Prime).card : ℝ) * log (2*P) := by
  let T := (Icc P (2*P)).filter Nat.Prime
  have hx : (32768 : ℝ) ≤ P := by exact_mod_cast hP
  have hp : 0 < (P : ℝ) := by linarith
  have h : 4^P < P * ((2*P)^((2*P).sqrt) * 4^(2*P/3) * (2*P)^T.card) :=
    lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom P (by omega))
      (Nat.mul_le_mul_left _ (binomial P (by omega)))
  rw [← @Nat.cast_lt ℝ] at h
  push_cast at h
  have hlog := log_lt_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at hlog
  have hs : ((2*P).sqrt : ℝ) ≤ √(2*(P:ℝ)) := by
    exact_mod_cast Real.nat_sqrt_le_real_sqrt (a := 2*P)
  have hd : (↑(2*P/3 : ℕ) : ℝ) ≤ 2*(P:ℝ)/3 := by
    exact Nat.cast_div_le.trans (by norm_cast)
  have hl₁ := mul_le_mul_of_nonneg_right hs (log_nonneg (by linarith : 1 ≤ 2*(P:ℝ)))
  have hl₂ := mul_le_mul_of_nonneg_right hd (log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  change _ ≤ (T.card : ℝ) * log (2*P)
  linarith only [error_bound hx, hlog, hl₁, hl₂]

/-- Explicit uniform bound for the logarithm times the reciprocal prime sum. -/
theorem explicit (P : ℕ) (hP : 32768 ≤ P) :
    log 4 / 24 ≤ log (P:ℝ) * (∑ p ∈ (Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p) := by
  let T := (Icc P (2*P)).filter Nat.Prime
  have hx : (32768 : ℝ) ≤ P := by exact_mod_cast hP
  have hp : 0 < (P:ℝ) := by linarith
  have hsum : (T.card : ℝ) ≤ 2*P * (∑ p ∈ T, (1:ℝ)/p) := by
    calc
      _ = ∑ _p ∈ T, (1:ℝ) := by simp
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp'
        obtain ⟨hmem,hpr⟩ := mem_filter.mp hp'
        have hpos : (0:ℝ) < p := by exact_mod_cast hpr.pos
        rw [← mul_div_assoc, mul_one, one_le_div hpos]
        exact_mod_cast (mem_Icc.mp hmem).2
  have hlog : log (2*P) ≤ 2*log (P:ℝ) := by
    have hl := log_le_log (by positivity) (show 2*(P:ℝ) ≤ (P:ℝ)^2 by nlinarith)
    rw [log_pow, Nat.cast_ofNat] at hl
    exact hl
  have hc : P / 6 * log 4 ≤ (T.card : ℝ) * log (2*P) := count P hP
  have hh := mul_le_mul hsum hlog (log_nonneg (by linarith)) (by positivity)
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ (P:ℝ) * (log (P:ℝ) * (∑ p ∈ T, (1:ℝ)/p))
  linarith only [hc, hh]

open Filter

theorem lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop,
    c ≤ Real.log (P:ℝ) * (∑ p ∈ (Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p) := by
  refine ⟨log 4 / 24, div_pos (log_pos (by norm_num)) (by norm_num), ?_⟩
  filter_upwards [eventually_ge_atTop 32768] with P hP
  exact explicit P hP

end Quartic.DyadicPrimes
