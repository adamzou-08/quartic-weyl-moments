import FourierIntegral
import Interval
import Centered

/-! The actual shifted Weyl sums on the unit interval. The fourth moments
of the shifts control the centered variance by finite orthogonality. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
namespace Quartic.FourierIntegral
open Quartic.WeylShift Quartic.ShiftSupport

def H (M L : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ g ∈ Icc 1 (M / L), ∫ a, ‖∑ p ∈ P, D M p g a‖ ^ 4 ∂circle

@[fun_prop]
theorem continuous_F (M : ℕ) : Continuous (F M) := by
  unfold F
  fun_prop

@[fun_prop]
theorem continuous_D (M p g : ℕ) : Continuous (D M p g) := by
  unfold D
  fun_prop

@[fun_prop]
theorem continuous_V (M L : ℕ) (P : Finset ℕ) : Continuous (V M L P) := by
  unfold V
  fun_prop

theorem F_integrable (M k : ℕ) : Integrable (fun a => ‖F M a‖ ^ k) circle :=
  on_circle (by fun_prop)

theorem D_integrable (M p g : ℕ) : Integrable (D M p g) circle :=
  on_circle (continuous_D M p g)

theorem shift_integrable (M g k : ℕ) (P : Finset ℕ) :
    Integrable (fun a => ‖∑ p ∈ P, D M p g a‖ ^ k) circle :=
  on_circle (by fun_prop)

theorem V_integrable (M L : ℕ) (P : Finset ℕ) : Integrable (V M L P) circle :=
  on_circle (continuous_V M L P)

theorem shift_sum (M g : ℕ) (P : Finset ℕ) (a : ℝ) :
    (∑ p ∈ P, D M p g a) = ∑ u ∈ terms M g P, phase a (freq g u) := by
  unfold terms D
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun p _ => ?_
  dsimp only
  rw [← sum_filter]
  refine sum_congr ?_ fun x _ => ?_
  · ext x
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  · unfold freq
    push_cast
    rfl

def band (M : ℕ) : Finset ℤ := Icc (-(M : ℤ)^4) ((M : ℤ)^4)

theorem zero_mem_band (M : ℕ) : (0 : ℤ) ∈ band M := by
  exact mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩

theorem shift_band (M g : ℕ) (P : Finset ℕ) :
    ∀ u ∈ terms M g P, ∀ v ∈ terms M g P, freq g u - freq g v ∈ band M := by
  intro u hu v hv
  obtain ⟨hu₀, hu₁⟩ := freq_bounds hu
  obtain ⟨hv₀, hv₁⟩ := freq_bounds hv
  exact mem_Icc.mpr ⟨by linarith, by linarith⟩

theorem shift_fourth (M g : ℕ) (P : Finset ℕ) :
    (∫ a, ‖∑ p ∈ P, D M p g a‖ ^ 4 ∂circle) =
      ∑ n ∈ band M, (coeff M g P n : ℝ)^2 := by
  simp_rw [shift_sum]
  exact fourth_diffs (terms M g P) (freq g) (band M) (shift_band M g P)

theorem shift_fourth_count (M g : ℕ) (P : Finset ℕ) :
    (∫ a, ‖∑ p ∈ P, D M p g a‖ ^ 4 ∂circle) =
    ((((terms M g P ×ˢ terms M g P) ×ˢ (terms M g P ×ˢ terms M g P)).filter fun p =>
        freq g p.1.1 + freq g p.1.2 = freq g p.2.1 + freq g p.2.2).card : ℝ) := by
  simp_rw [shift_sum]
  exact fourth (terms M g P) (freq g)

theorem V_expansion (M L : ℕ) (P : Finset ℕ) (a : ℝ) :
    (V M L P a : ℂ) =
      ∑ n ∈ band M, ((∑ g ∈ Icc 1 (M/L), (coeff M g P n : ℝ) : ℝ) : ℂ) * phase a n := by
  unfold V
  simp_rw [shift_sum, Complex.ofReal_sum, sum_mul]
  rw [sum_comm (s := band M)]
  refine sum_congr rfl fun g _ => ?_
  exact expansion a (terms M g P) (freq g) (band M) (shift_band M g P)

theorem V_mean (M L : ℕ) (P : Finset ℕ) :
    (∫ a, V M L P a ∂circle) = ∑ g ∈ Icc 1 (M/L), (coeff M g P 0 : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [V_expansion]
  rw [integral_finsetSum (band M) (by intros; apply on_circle; fun_prop)]
  simp_rw [integral_const_mul, integral_phase, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', ite_eq_left (zero_mem_band M)]

theorem V_centered (M L : ℕ) (P : Finset ℕ) (a : ℝ) :
    ((V M L P a - ∫ u, V M L P u ∂circle : ℝ) : ℂ) =
      ∑ n ∈ (band M).erase 0, ((∑ g ∈ Icc 1 (M/L), (coeff M g P n : ℝ) : ℝ) : ℂ) *
        phase a n := by
  rw [Complex.ofReal_sub, V_expansion, V_mean,
    ← add_sum_erase _ _ (zero_mem_band M)]
  simp [phase]

theorem V_variance (M L : ℕ) (P : Finset ℕ) :
    (∫ a, (V M L P a - ∫ u, V M L P u ∂circle)^2 ∂circle) ≤ (tauCap M : ℝ) * H M L P := by
  calc
    _ = ∑ n ∈ (band M).erase 0, (∑ g ∈ Icc 1 (M/L), (coeff M g P n : ℝ)) ^ 2 := by
      rw [← parseval ((band M).erase 0)
        (fun n => ∑ g ∈ Icc 1 (M/L), (coeff M g P n : ℝ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      dsimp only
      rw [← V_centered, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ _ := by
      apply (centered M P (Icc 1 (M/L)) (band M)).trans
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      unfold H
      refine sum_le_sum fun g _ => ?_
      rw [shift_fourth]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _


theorem V_mean_bound (M : ℕ) {L : ℕ} {P : Finset ℕ}
    (hL : 0 < L) (hP : P ⊆ Icc L (2 * L)) :
    (∫ a, V M L P a ∂circle) ≤ 2 * (tauCap M : ℝ) * (M : ℝ)^2 := by
  rw [V_mean]
  have hp : ∀ p ∈ P, 0 < p := fun _ h => hL.trans_le (mem_Icc.mp (hP h)).1
  have hc : P.card ≤ 2 * L := by
    apply (card_le_card hP).trans
    rw [Nat.card_Icc]
    omega
  have hs := all_zero_uniform M P (Icc 1 (M/L)) (fun g h => (mem_Icc.mp h).1) hp
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hs
  have ht : ∑ g ∈ Icc 1 (M/L), coeff M g P 0 ≤ 2 * tauCap M * M^2 := by
    calc
      _ ≤ _ := hs
      _ ≤ M / L * (2 * L * M * tauCap M) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
      _ = 2 * tauCap M * M * (M/L * L) := by ring
      _ ≤ 2 * tauCap M * M * M := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  exact_mod_cast ht

theorem actual_four {M L : ℕ} {P : Finset ℕ} {W B : ℝ}
    (hL : 0 < L) (hP : P ⊆ Icc L (2 * L))
    (hW : W = ∑ p ∈ P, (1 : ℝ) / p) (hpos : 0 < W)
    (hML : L^2 ≤ M/L)
    (h₄ : (∫ a, ‖F M a‖ ^ 4 ∂circle) ≤ B * (M:ℝ)^2) :
    (∫ a, ‖F M a‖ ^ 8 ∂circle) ≤
      2*(32/W^2)*B*(1+2*(tauCap M : ℝ))*((M/L:ℕ):ℝ)*(M:ℝ)^4 +
      (32/W^2)^2*(tauCap M : ℝ)*((M/L:ℕ):ℝ)^2*H M L P := by
  exact interval_four circle hL hP hW hpos hML (by positivity)
    (F_integrable M 4) (F_integrable M 8) (V_integrable M L P)
    (on_circle (by fun_prop)) h₄ (V_mean_bound M hL hP) (V_variance M L P)

end Quartic.FourierIntegral
