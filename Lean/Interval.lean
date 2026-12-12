import Absorb
import WeylShift

/-! The full-interval pointwise average feeds directly into the exact
integral inequality. H is the sum of fourth moments and W is the harmonic
weight. Orthogonality estimates are still separate inputs. -/
set_option autoImplicit false
open MeasureTheory Finset
noncomputable section
namespace Quartic.WeylShift

theorem interval_four {M L : ℕ} {P : Finset ℕ} {W B C D₀ H : ℝ}
    (μ : Measure ℝ)
    (hL : 0 < L) (hP : P ⊆ Icc L (2 * L))
    (hW : W = ∑ p ∈ P, (1 : ℝ) / p) (hpos : 0 < W)
    (hML : L^2 ≤ M/L) (hC : 0 ≤ C)
    (hi₄ : Integrable (fun a => ‖F M a‖ ^ 4) μ)
    (hi₈ : Integrable (fun a => ‖F M a‖ ^ 8) μ)
    (hiV : Integrable (V M L P) μ)
    (hiW : Integrable (fun a => (V M L P a - ∫ u, V M L P u ∂μ)^2) μ)
    (h₄ : (∫ a, ‖F M a‖ ^ 4 ∂μ) ≤ B * (M:ℝ)^2)
    (hV : (∫ a, V M L P a ∂μ) ≤ C * (M:ℝ)^2)
    (hc : (∫ a, (V M L P a - ∫ u, V M L P u ∂μ)^2 ∂μ) ≤ D₀ * H) :
    (∫ a, ‖F M a‖ ^ 8 ∂μ) ≤
      2*(32/W^2)*B*(1+C)*((M/L:ℕ):ℝ)*(M:ℝ)^4 +
      (32/W^2)^2*D₀*((M/L:ℕ):ℝ)^2*H := by
  exact Absorb.fourth_to_eighth (P := (L:ℝ)) (by exact_mod_cast hML) (by positivity)
    hC hi₄ hi₈ hiV hiW (fun a => dyadic_three M a hL hP hW hpos) h₄ hV hc

end Quartic.WeylShift
