import BoxCost
import Mathlib.Data.Nat.Cast.Field

/-! Complementary divisor substitution for the translated grid estimate. -/
set_option autoImplicit false
open Finset
namespace Quartic.BoxCost

theorem reindex {b : ℕ} (hb : 0 < b) (X Y Z : ℝ) :
    (∑ q ∈ b.divisors, (X+q)*(Y+q)*(Z+q) / ((b : ℝ)*q)) =
      cost b X Y Z := by
  have m (d : ℕ) (hd : d ∈ b.divisors) : b / d ∈ b.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hb.ne'⟩
  have inv (d : ℕ) (hd : d ∈ b.divisors) : b / (b / d) = d := by
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_mem_divisors (m d hd))
      (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  unfold cost
  rw [div_eq_mul_inv, sum_mul]
  refine (sum_bij' (fun d _ => b/d) (fun d _ => b/d) m m inv inv ?_).symm
  intro d hd
  have hp := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity : (d : ℝ) ≠ 0)]
  field_simp

end Quartic.BoxCost
