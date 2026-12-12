import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Squarefree expansion of the product majorant for the Gram kernel.
The product over no primes and the divisor sum at b=1 are both included. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Quartic.Expansion

def mask (q : ℕ) (x y z : ℤ) : ℝ :=
  if (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y ∧ (q : ℤ) ∣ z then 1 else 0

theorem primeProductIndicator (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℤ) :
    (∏ p ∈ s, if (p : ℤ) ∣ n then (1 : ℝ) else 0) =
      if ((∏ p ∈ s, p : ℕ) : ℤ) ∣ n then 1 else 0 := by
  by_cases hall : ∀ p ∈ s, (p : ℤ) ∣ n
  · have hd : ((∏ p ∈ s, p : ℕ) : ℤ) ∣ n := by
      rw [Int.natCast_dvd]
      by_cases hn : n.natAbs = 0
      · rw [hn]
        exact dvd_zero _
      · have hsub : s ⊆ n.natAbs.primeFactors := by
          intro p hp
          exact (hs p hp).mem_primeFactors (Int.natCast_dvd.mp (hall p hp)) hn
        exact (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans
          (Nat.prod_primeFactors_dvd n.natAbs)
    rw [ite_eq_left hd]
    exact prod_eq_one (fun p hp => ite_eq_left (hall p hp))
  · obtain ⟨p, hp, hpn⟩ : ∃ p ∈ s, ¬ (p : ℤ) ∣ n := by
      by_contra e
      exact hall fun p hp => by_contra fun h => e ⟨p,hp,h⟩
    have hd : ¬ ((∏ p ∈ s, p : ℕ) : ℤ) ∣ n := fun e => hpn
      (Int.natCast_dvd.mpr ((dvd_prod_of_mem (fun p : ℕ => p) hp).trans (Int.natCast_dvd.mp e)))
    rw [ite_eq_right hd]
    exact prod_eq_zero hp (ite_eq_right hpn)

theorem indicator {b : ℕ} (hb : Squarefree b) (n : ℤ) :
    (∏ r ∈ b.primeFactors, if (r : ℤ) ∣ n then (1 : ℝ) else 0) =
      if (b : ℤ) ∣ n then 1 else 0 := by
  rw [primeProductIndicator _ (fun _ h => Nat.prime_of_mem_primeFactors h),
      Nat.prod_primeFactors_of_squarefree hb]

theorem maskSplit (q : ℕ) (x y z : ℤ) :
    mask q x y z = (if (q : ℤ) ∣ x then (1 : ℝ) else 0) *
      (if (q : ℤ) ∣ y then 1 else 0) * (if (q : ℤ) ∣ z then 1 else 0) := by
  simp only [mask]
  split_ifs <;> simp_all

theorem maskProduct (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (x y z : ℤ) :
    (∏ p ∈ s, mask p x y z) = mask (∏ p ∈ s, p) x y z := by
  simp only [maskSplit, prod_mul_distrib, primeProductIndicator s hs]

theorem divisorExpansion {b : ℕ} (hb : Squarefree b) (x y z : ℤ) :
    (∏ r ∈ b.primeFactors, (1 + (r : ℝ)^2 * mask r x y z)) =
      ∑ q ∈ b.divisors, (q : ℝ)^2 * mask q x y z := by
  rw [prod_one_add]
  refine sum_bij' (fun s _ => ∏ r ∈ s, r) (fun q _ => q.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd b), hb.ne_zero⟩
  · intro q hq
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hq) hb.ne_zero)
  · intro s hs
    exact Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)
  · intro q hq
    exact Nat.prod_primeFactors_of_squarefree (hb.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq))
  · intro s hs
    have hpr : ∀ p ∈ s, p.Prime :=
      fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)
    rw [prod_mul_distrib, prod_pow, maskProduct s hpr, Nat.cast_prod]

theorem expansion {b : ℕ} (hb : Squarefree b) (x y z : ℤ) :
    (∏ r ∈ b.primeFactors, (10 * (r : ℝ) * mask r x y z + 10 / (r : ℝ))) =
      (10^b.primeFactors.card / (b : ℝ)) *
        ∑ q ∈ b.divisors, (q : ℝ)^2 * mask q x y z := by
  have hnormal : (∏ r ∈ b.primeFactors, 10 / (r : ℝ)) = 10^b.primeFactors.card / (b : ℝ) := by
    rw [prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hb]
  rw [← hnormal, ← divisorExpansion hb, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro p hp
  have h : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  field_simp
  ring

/-- The power loss is bounded by the fourth power of the divisor count. -/
theorem tenBound {b : ℕ} (hb : Squarefree b) :
    (10 : ℝ)^b.primeFactors.card ≤ (b.divisors.card : ℝ)^4 := by
  have hcard : 2^b.primeFactors.card ≤ b.divisors.card := by
    rw [← card_powerset]
    apply card_le_card_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p)
    · intro s hs
      exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd b), hb.ne_zero⟩
    · intro s hs t ht h
      have hs' : ∀ p ∈ s, p.Prime :=
        fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
      have ht' : ∀ p ∈ t, p.Prime :=
        fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
      exact (Nat.primeFactors_prod hs').symm.trans
        ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod ht'))
  have hn : (10 : ℕ)^b.primeFactors.card ≤ b.divisors.card^4 := by
    calc
      _ ≤ (2^4 : ℕ)^b.primeFactors.card := Nat.pow_le_pow_left (by decide) _
      _ = (2^b.primeFactors.card)^4 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hcard _
  exact_mod_cast hn

end Quartic.Expansion
