import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Integration and absorption in the passage from (3) to (4).
Take μ to be Lebesgue measure restricted to the unit interval for the paper.
The proof uses a pointwise completed square before integration. No mixed
integral, Cauchy–Schwarz estimate, or integrated version of (3) is an input.
-/

set_option autoImplicit false

open MeasureTheory

namespace Quartic.Absorb

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]

/-- Absorb the mixed term using the nonnegativity of (x - c * w)². -/
theorem square_le {x b c w : ℝ} (hx : 0 ≤ x) (h : x ≤ b + c * w) :
    x ^ 2 ≤ 2 * b * x + c ^ 2 * w ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_right h hx, sq_nonneg (x - c * w)]

/-- An integral form suitable for x = ‖F‖⁴ and w = V - ∫ V. -/
theorem integrate {μ : Measure α} {x w : α → ℝ} {b c : ℝ}
    (hx : ∀ a, 0 ≤ x a) (h : ∀ a, x a ≤ b + c * w a)
    (hi : Integrable x μ) (hi₂ : Integrable (fun a => x a ^ 2) μ)
    (hw₂ : Integrable (fun a => w a ^ 2) μ) :
    (∫ a, x a ^ 2 ∂μ) ≤ 2 * b * (∫ a, x a ∂μ) + c ^ 2 * (∫ a, w a ^ 2 ∂μ) := by
  calc
    _ ≤ ∫ a, (2 * b * x a + c ^ 2 * w a ^ 2) ∂μ :=
      integral_mono hi₂ ((hi.const_mul (2 * b)).add (hw₂.const_mul (c ^ 2)))
        (fun a => square_le (hx a) (h a))
    _ = _ := by
      rw [integral_add (hi.const_mul _) (hw₂.const_mul _),
        integral_const_mul, integral_const_mul]

/-- The four losses A, B, C, D come respectively from (3), the fourth
moment, the constant coefficient of V, and its centered second moment. -/
theorem fourth_to_eighth {μ : Measure α} {F : α → E} {V : α → ℝ}
    {P R M H A B C D : ℝ} (hPR : P ^ 2 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hi₄ : Integrable (fun a => ‖F a‖ ^ 4) μ)
    (hi₈ : Integrable (fun a => ‖F a‖ ^ 8) μ)
    (_hiV : Integrable V μ)
    (hiW : Integrable (fun a => (V a - ∫ u, V u ∂μ) ^ 2) μ)
    (h₃ : ∀ a, ‖F a‖ ^ 4 ≤ A * (P ^ 2 * M ^ 2 + R * V a))
    (h₄ : (∫ a, ‖F a‖ ^ 4 ∂μ) ≤ B * M ^ 2)
    (hV : (∫ a, V a ∂μ) ≤ C * M ^ 2)
    (hW : (∫ a, (V a - ∫ u, V u ∂μ) ^ 2 ∂μ) ≤ D * H) :
    (∫ a, ‖F a‖ ^ 8 ∂μ) ≤
      2 * A * B * (1 + C) * R * M ^ 4 + A ^ 2 * D * R ^ 2 * H := by
  have hR := (sq_nonneg P).trans hPR
  let b := A * (1 + C) * R * M ^ 2
  have hb : 0 ≤ 2 * b := by unfold b; positivity
  have h (a : α) : ‖F a‖ ^ 4 ≤ b + A * R * (V a - ∫ u, V u ∂μ) := by
    refine (h₃ a).trans ?_
    unfold b
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPR
      (sq_nonneg M)) hA, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hR) hA]
  have he (a : α) : ‖F a‖ ^ 8 = (‖F a‖ ^ 4) ^ 2 := by rw [← pow_mul]
  simp_rw [he] at hi₈ ⊢
  calc
    _ ≤ 2 * b * (∫ a, ‖F a‖ ^ 4 ∂μ) + (A * R) ^ 2 *
        (∫ a, (V a - ∫ u, V u ∂μ) ^ 2 ∂μ) :=
      integrate (fun a => by positivity) h hi₄ hi₈ hiW
    _ ≤ 2 * b * (B * M ^ 2) + (A * R) ^ 2 * (D * H) :=
      add_le_add (mul_le_mul_of_nonneg_left h₄ hb)
        (mul_le_mul_of_nonneg_left hW (sq_nonneg _))
    _ = _ := by unfold b; ring

/-- A common loss K at each of the four inputs costs at most 4 K³ in (4). -/
theorem equation_four {μ : Measure α} {F : α → E} {V : α → ℝ}
    {P R M H K : ℝ} (hPR : P ^ 2 ≤ R) (hK : 1 ≤ K) (hH : 0 ≤ H)
    (hi₄ : Integrable (fun a => ‖F a‖ ^ 4) μ)
    (hi₈ : Integrable (fun a => ‖F a‖ ^ 8) μ)
    (hiV : Integrable V μ)
    (hiW : Integrable (fun a => (V a - ∫ u, V u ∂μ) ^ 2) μ)
    (h₃ : ∀ a, ‖F a‖ ^ 4 ≤ K * (P ^ 2 * M ^ 2 + R * V a))
    (h₄ : (∫ a, ‖F a‖ ^ 4 ∂μ) ≤ K * M ^ 2)
    (hV : (∫ a, V a ∂μ) ≤ K * M ^ 2)
    (hW : (∫ a, (V a - ∫ u, V u ∂μ) ^ 2 ∂μ) ≤ K * H) :
    (∫ a, ‖F a‖ ^ 8 ∂μ) ≤ 4 * K ^ 3 * (R * M ^ 4 + R ^ 2 * H) := by
  have hR := (sq_nonneg P).trans hPR
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine (fourth_to_eighth hPR hK₀ hK₀ hi₄ hi₈ hiV hiW h₃ h₄ hV hW).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hK
    (show 0 ≤ K ^ 2 * R * M ^ 4 by positivity),
    show 0 ≤ K ^ 3 * R ^ 2 * H by positivity]

end Quartic.Absorb
