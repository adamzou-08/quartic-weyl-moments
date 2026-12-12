import Good
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-! A nonexceptional tuple of signed primes yields a primitive row of
cubes over ℤ. The witnesses are the two Bézout coefficients supported on
two coordinates with different underlying primes. -/
set_option autoImplicit false
open Finset
namespace Quartic.Primitive

theorem distinct (a : Fin 4 → ℤ) (hs : ∀ s : Fin 4 → Bool, Good.signed a s ≠ 0) :
    ∃ j, (a 0).natAbs ≠ (a j).natAbs := by
  by_contra! he
  have h4 (j : Fin 4) : a j ^ 4 = a 0 ^ 4 := by
    have hh := Int.natAbs_eq_iff_sq_eq.mp (he j).symm
    change a j ^ (2*2 : ℕ) = a 0 ^ (2*2 : ℕ)
    rw [pow_mul, pow_mul, hh]
  apply hs ![true, true, false, false]
  unfold Good.signed
  rw [Fin.sum_univ_four]
  simp [h4 1, h4 2, h4 3]

theorem primitive (a : Fin 4 → ℤ) (ha : ∀ i, (a i).natAbs.Prime)
    (hs : ∀ s : Fin 4 → Bool, Good.signed a s ≠ 0) :
    ∃ u : Fin 4 → ℤ, ∑ i, (a i)^3 * u i = 1 := by
  obtain ⟨j,hj⟩ := distinct a hs
  let x := a 0 ^ 3
  let y := a j ^ 3
  have h : (a 0).natAbs.Coprime (a j).natAbs :=
    (Nat.coprime_primes (ha 0) (ha j)).mpr hj
  have hg : x.gcd y = 1 := by
    change Nat.Coprime x.natAbs y.natAbs
    unfold x y
    rw [Int.natAbs_pow, Int.natAbs_pow]
    exact (h.pow_left 3).pow_right 3
  refine ⟨fun i => (if i = 0 then Int.gcdA x y else 0) +
    (if i = j then Int.gcdB x y else 0), ?_⟩
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  change x * Int.gcdA x y + y * Int.gcdB x y = 1
  rw [← Int.gcd_eq_gcd_ab, hg, Nat.cast_one]

end Quartic.Primitive
