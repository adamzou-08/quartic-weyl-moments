import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The diagonal cubic and linear form on a two-coordinate chart.
All identities hold over any field once the two mixed coefficients vanish. -/
set_option autoImplicit false
namespace Quartic.Split

variable {F : Type} [Field F]

/-- One nonzero row with one active dependent coordinate. -/
theorem paired {a c x : F} (ha : a ≠ 0)
    (hL : a^3 + c^3*x = 0) (hC : a + c*x^3 = 0) : a^8 = c^8 := by
  apply mul_left_cancel₀ ha
  calc
    a * a^8 = (a^3)^3 := by ring
    _ = (-(c^3*x))^3 := by rw [eq_neg_of_add_eq_zero_left hL]
    _ = (-(c*x^3)) * c^8 := by ring
    _ = a * c^8 := by rw [← eq_neg_of_add_eq_zero_left hC]

/-- Neither column of the two remaining linear forms can mix the two
parameters. The two surviving columns must pair with distinct pivots. -/
theorem split (a b c d x y z w : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (L1 : a^3 + c^3*x + d^3*y = 0) (L2 : b^3 + c^3*z + d^3*w = 0)
    (C1 : a + c*x^3 + d*y^3 = 0) (C2 : b + c*z^3 + d*w^3 = 0)
    (M1 : c*x^2*z + d*y^2*w = 0) (M2 : c*x*z^2 + d*y*w^2 = 0) :
    (a^8 = c^8 ∧ b^8 = d^8) ∨ (a^8 = d^8 ∧ b^8 = c^8) := by
  have hxz : x*z = 0 := by
    by_contra h
    have e : c * (x*z) * (x*w-y*z) = 0 := by
      linear_combination w * M1 - y * M2
    have det := (mul_eq_zero.mp e).resolve_left (mul_ne_zero hc h)
    have az : a * z = 0 := by
      linear_combination z * C1 - x * M1 + d*y^2 * det
    exact h (mul_eq_zero.mpr (Or.inr ((mul_eq_zero.mp az).resolve_left ha)))
  have hyw : y*w = 0 := by
    have e : d * y^2 * w = 0 := by
      linear_combination M1 - c*x * hxz
    rcases mul_eq_zero.mp e with hy | hw
    · have hyy := (mul_eq_zero.mp hy).resolve_left hd
      rw [sq] at hyy
      exact mul_eq_zero.mpr (Or.inl ((mul_eq_zero.mp hyy).elim id id))
    · exact mul_eq_zero.mpr (Or.inr hw)
  rcases mul_eq_zero.mp hxz with hx | hz <;> rcases mul_eq_zero.mp hyw with hy | hw
  · exact (ha (by simpa [hx,hy] using C1)).elim
  · exact Or.inr ⟨paired (x := y) ha (by simpa [hx] using L1) (by simpa [hx] using C1),
      paired (x := z) hb (by simpa [hw] using L2) (by simpa [hw] using C2)⟩
  · exact Or.inl ⟨paired (x := x) ha (by simpa [hy] using L1) (by simpa [hy] using C1),
      paired (x := w) hb (by simpa [hz] using L2) (by simpa [hz] using C2)⟩
  · exact (hb (by simpa [hz,hw] using C2)).elim

lemma signs {a b : F} (h : a^8 = b^8) : a^4 = b^4 ∨ a^4 = -(b^4) := by
  have e : (a^4-b^4) * (a^4+b^4) = 0 := by linear_combination h
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

end Quartic.Split
