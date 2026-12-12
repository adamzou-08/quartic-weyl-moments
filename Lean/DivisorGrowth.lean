import Assembly
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Subpower growth of the explicit maximum of the number of divisors.
All constants in the prime-power estimate depend on k alone. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter Finset
namespace Quartic.DivisorGrowth
open Assembly

/-- A fixed power of the exponent can be absorbed into a geometric
sequence, uniformly in all nonnegative integer exponents. -/
theorem geometric (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ e : ℕ, (e+1)^k ≤ C * 2^e := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N^k + 2, by omega, ?_⟩
  intro e
  by_cases he : N ≤ e+1
  · have hu : ((↑(e+1) : ℝ)^k) / 2^(e+1) < 1 := hN _ he
    have hlt : (e+1)^k < 2^(e+1) := by
      rw [div_lt_iff₀ (by positivity), one_mul] at hu
      exact_mod_cast hu
    exact hlt.le.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega))
  · exact (Nat.pow_le_pow_left (le_of_not_ge he) k).trans
      ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))

/-- For large primes the local constant is 1. At most 2^k of the
remaining primes can occur in any one factorization. -/
theorem divisorPower (k : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card^k ≤ D * n := by
  obtain ⟨C,hC,hc⟩ := geometric k
  refine ⟨C^(2^k), ?_⟩
  intro n hn
  let price := fun p : ℕ => if p < 2^k then C else 1
  have hprice : ∏ p ∈ n.primeFactors, price p ≤ C^(2^k) := by
    unfold price
    rw [← prod_filter, prod_const]
    refine Nat.pow_le_pow_right hC ?_
    have inc : (n.primeFactors.filter fun p => p < 2^k) ⊆ range (2^k) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    exact (card_le_card inc).trans_eq (card_range _)
  have localBound (p : ℕ) (hp : p ∈ n.primeFactors) (e : ℕ) :
      (e+1)^k ≤ price p * p^e := by
    unfold price
    split
    · exact (hc e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.prime_of_mem_primeFactors hp).two_le _))
    · rename_i large
      rw [one_mul]
      calc
        _ ≤ (2^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
        _ = (2^k)^e := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt large) _
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1)^k := by
      rw [Nat.card_divisors hn.ne', prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, price p * p^(n.factorization p) :=
      prod_le_prod fun p hp => localBound p hp _
    _ ≤ C^(2^k) * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne']
      exact Nat.mul_le_mul_right _ hprice

/-- Passing to the maximum keeps the very same constant. -/
theorem maximumPower (k : ℕ) :
    ∃ D : ℕ, ∀ m : ℕ, 0 < m → (maxTau m)^k ≤ D * m := by
  obtain ⟨D,hD⟩ := divisorPower k
  refine ⟨D, ?_⟩
  intro m hm
  obtain ⟨n,hn,he⟩ := exists_mem_eq_sup (Icc 1 m)
    ⟨m,mem_Icc.mpr ⟨hm,le_rfl⟩⟩ (fun n : ℕ => n.divisors.card)
  unfold maxTau
  rw [he]
  exact (hD n (mem_Icc.mp hn).1).trans (Nat.mul_le_mul_left _ (mem_Icc.mp hn).2)

/-- Uniform in all positive arguments at most n^d for a fixed d.
The extra power n in n^(d+1) absorbs the fixed integer constant. -/
theorem maxTau_pow_le (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (maxTau (n^d) : ℝ) ≤ (n : ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((d : ℝ)+1)/ε)
  have hkpos : 0 < k := by
    exact_mod_cast lt_trans (by positivity : (0 : ℝ) < ((d : ℝ)+1)/ε) hk
  have he : ((d+1 : ℕ) : ℝ) ≤ ε * k := by
    rw [Nat.cast_add, Nat.cast_one, mul_comm]
    exact ((div_lt_iff₀ hε).mp hk).le
  obtain ⟨D,hD⟩ := maximumPower k
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop 1] with n hdn hn
  have hnat : (maxTau (n^d))^k ≤ n^(d+1) :=
    (hD _ (Nat.pow_pos hn)).trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hdn)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hkpos.ne').mp
  calc
    _ ≤ (n : ℝ)^(d+1 : ℕ) := by exact_mod_cast hnat
    _ = (n : ℝ)^((d+1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (n : ℝ)^(ε*k) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) he
    _ = _ := Real.rpow_mul_natCast (by positivity) _ _

theorem maxTau_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (maxTau n : ℝ) ≤ (n : ℝ)^ε := by
  simpa only [pow_one] using maxTau_pow_le 1 ε hε

end Quartic.DivisorGrowth
