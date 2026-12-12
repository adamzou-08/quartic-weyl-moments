import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! Integer widths for the three reduced lattice directions. -/
set_option autoImplicit false

namespace Quartic.LatticeReduce

open Finset

/-- Use the largest admissible integer in each direction. The joint bound
follows by squaring, with no division or real rounding. -/
theorem widths (M P : ℕ) (a : Fin 3 → ℕ) (hM : P^3 ≤ M) (hP : 1 ≤ P)
    (ha : ∀ i, 1 ≤ a i) (hlo : P^6 ≤ ∏ i, a i)
    (hhi : (∏ i, a i) ≤ 2048*P^6) :
    ∃ X : Fin 3 → ℕ, (∀ i, 1 ≤ X i ∧ X i ≤ 64*M*P^3) ∧
      (∀ i (d : ℤ), d^2*(a i : ℤ) ≤ 512*(M : ℤ)^2 → 2*d.natAbs ≤ X i) ∧
      (∏ i, X i)*P^3 ≤ 1000000*M^3 := by
  have hp3 : 1 ≤ P^3 := Nat.one_le_pow 3 P hP
  have hm : 1 ≤ M := hp3.trans hM
  have htop : 1 ≤ 64*M := Nat.le_trans hm (Nat.le_mul_of_pos_left M (by decide))
  have h1 (i : Fin 3) : 1^2*a i ≤ 2048*M^2 := by
    rw [one_pow, one_mul]
    calc
      a i ≤ ∏ j, a j := single_le_prod (fun j _ => ha j) (mem_univ i)
      _ ≤ 2048*P^6 := hhi
      _ = 2048*(P^3)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 2)
  let X := fun i : Fin 3 => Nat.findGreatest (fun t => t^2*a i ≤ 2048*M^2) (64*M)
  have hX (i : Fin 3) : (X i)^2*a i ≤ 2048*M^2 :=
    Nat.findGreatest_spec (P := fun t => t^2*a i ≤ 2048*M^2) htop (h1 i)
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Nat.le_findGreatest (P := fun t => t^2*a i ≤ 2048*M^2) htop (h1 i),
      (Nat.findGreatest_le _).trans (Nat.le_mul_of_pos_right _ hp3)⟩
  · intro i d hd
    rw [← Int.natAbs_pow_two d] at hd
    have hn : d.natAbs^2*a i ≤ 512*M^2 := by exact_mod_cast hd
    have hadm : (2*d.natAbs)^2*a i ≤ 2048*M^2 := by
      calc
        _ = 4*(d.natAbs^2*a i) := by ring
        _ ≤ 4*(512*M^2) := Nat.mul_le_mul_left _ hn
        _ = _ := by ring
    apply Nat.le_findGreatest (P := fun t => t^2*a i ≤ 2048*M^2) _ hadm
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    calc
      _ ≤ (2*d.natAbs)^2*a i := Nat.le_mul_of_pos_right _ (ha i)
      _ ≤ 2048*M^2 := hadm
      _ ≤ 4096*M^2 := Nat.mul_le_mul_right _ (by decide)
      _ = (64*M)^2 := by ring
  · apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    calc
      _ = (∏ i, X i)^2 * P^6 := by ring
      _ ≤ (∏ i, X i)^2 * (∏ i, a i) := Nat.mul_le_mul_left _ hlo
      _ = ∏ i, (X i)^2 * a i := by rw [prod_mul_distrib, prod_pow]
      _ ≤ ∏ _i : Fin 3, 2048*M^2 := prod_le_prod fun i _ => hX i
      _ = (2048*M^2)^3 := by rw [prod_const, card_univ, Fintype.card_fin]
      _ = (2048^3)*M^6 := by ring
      _ ≤ (1000000^2)*M^6 := Nat.mul_le_mul_right _ (by decide)
      _ = (1000000*M^3)^2 := by ring

end Quartic.LatticeReduce
