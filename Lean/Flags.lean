import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-! Double counting incidences in a finite projective plane. -/
set_option autoImplicit false
namespace Quartic.Flags

open Finset
variable {I J : Type} [Fintype I]

/-- Number of selected points on the line indexed by i. -/
def weight (S : Finset J) (e : I → J → Bool) (i : I) : ℕ :=
  (S.filter fun p => e i p = true).card

theorem flags (S : Finset J) (e : I → J → Bool) {r : ℕ}
    (h₁ : ∀ p : J, (univ.filter fun i => e i p = true).card = r + 1) :
    ∑ i, weight S e i = S.card * (r + 1) := by
  simp only [weight, card_filter]
  rw [sum_comm]
  simp only [← card_filter, h₁, sum_const, Nat.nsmul_eq_mul]

/-- Bound the size of a set meeting each line in at most three points. -/
theorem cap (S : Finset J) (e : I → J → Bool) {r : ℕ}
    (h₁ : ∀ p : J, (univ.filter fun i => e i p = true).card = r + 1)
    (hr : 1 ≤ r) (hc : Fintype.card I = r ^ 2 + r + 1)
    (hd : ∀ i, weight S e i ≤ 3) : S.card ≤ 6 * r := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
  calc
    S.card * (r + 1) = ∑ i, weight S e i := (flags S e h₁).symm
    _ ≤ ∑ _i : I, (3 : ℕ) := sum_le_sum fun i _ => hd i
    _ = (r ^ 2 + r + 1) * 3 := by rw [sum_const, card_univ, hc, Nat.nsmul_eq_mul]
    _ ≤ (r ^ 2 + r + r) * 3 := Nat.mul_le_mul_right 3 (Nat.add_le_add_left hr _)
    _ ≤ 6 * r * (r + 1) := by
      calc
        _ ≤ (r ^ 2 + r + r) * 3 + 3 * r ^ 2 := Nat.le_add_right _ _
        _ = _ := by ring

/-- The pencil through q sees every selected point once, with r extra
incidences when q itself belongs to the selected set. -/
theorem through (S : Finset J) (e : I → J → Bool) {r : ℕ}
    (h₁ : ∀ p : J, (univ.filter fun i => e i p = true).card = r + 1)
    (h₂ : ∀ p q : J, p ≠ q → (univ.filter fun i => e i p = true ∧ e i q = true).card = 1)
    (q : J) [DecidableEq J] :
    ∑ i, (if e i q = true then weight S e i else 0) =
      S.card + (if q ∈ S then r else 0) := by
  rw [← sum_filter]
  simp only [weight, card_filter]
  rw [sum_comm]
  simp only [← card_filter, filter_filter]
  calc
    _ = ∑ p ∈ S, (1 + if q = p then r else 0) := by
      refine sum_congr rfl fun p _ => ?_
      by_cases h : q = p
      · subst p
        simpa only [and_self, ite_true, Nat.add_comm 1 r] using h₁ q
      · rw [h₂ q p h, ite_eq_right h, Nat.add_zero]
    _ = _ := by rw [sum_add_distrib, sum_ite_eq, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]

end Quartic.Flags
