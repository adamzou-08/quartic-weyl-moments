import PrimeAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The residue-pair form of the average equals the explicit interval shift.
The parameter L is the lower bound on the moduli and H their harmonic sum. -/

set_option autoImplicit false
open Finset
open scoped ComplexConjugate
noncomputable section

namespace Quartic.WeylShift
open Quartic.PrimeAverage

/-- An exact reindexing for arbitrary coefficients, without any norm hypothesis. -/
theorem pair_eq_shift (s : Finset ℕ) (a : ℕ → ℂ) {p g : ℕ}
    (hp : 0 < p) (hg : 0 < g) :
    pairSum s a p g =
      ∑ j ∈ s with j + g * p ∈ s, a (j + g * p) * conj (a j) := by
  let f (i j : ℕ) := if j + g * p = i then a (j + g * p) * conj (a j) else (0 : ℂ)
  calc
    _ = ∑ r : Fin p, ∑ i ∈ residueClass s p r, ∑ j ∈ s, f i j := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun i hi => ?_
      obtain ⟨_, hi⟩ := mem_filter.mp hi
      simp only [residueClass, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      unfold f
      by_cases hj : j + g * p = i
      · subst i
        rw [Nat.add_mul_mod_self_right] at hi
        simp only [hi, ite_true, Nat.lt_add_of_pos_right (Nat.mul_pos hg hp),
          Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hp]
      · rw [ite_eq_right hj]
        split_ifs with hmod hlt hdiv
        · exact (hj (hdiv ▸ (shift_quotient hp le_rfl le_rfl hlt
            (hi.trans hmod.symm)).2)).elim
        all_goals rfl
    _ = ∑ i ∈ s, ∑ j ∈ s, f i j := sum_classes s (fun i => ∑ j ∈ s, f i j) hp
    _ = _ := by
      rw [sum_comm, sum_filter]
      exact sum_congr rfl fun j _ => by simp [f]

def phase (α t : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * α * t) : ℂ) * Complex.I)

theorem phase_norm (α t : ℝ) : ‖phase α t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_diff (α x y : ℝ) :
    phase α x * conj (phase α y) = phase α (x - y) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  push_cast
  congr 1
  ring

def F (M : ℕ) (α : ℝ) := ∑ x ∈ Icc 1 M, phase α ((x : ℝ) ^ 4)

def D (M p g : ℕ) (α : ℝ) :=
  ∑ x ∈ Icc 1 M with x + g * p ≤ M,
    phase α (((x + g * p : ℕ) : ℝ) ^ 4 - (x : ℝ) ^ 4)

theorem pair_eq_D (M : ℕ) (α : ℝ) {p g : ℕ} (hp : 0 < p) (hg : 0 < g) :
    pairSum (Icc 1 M) (fun x => phase α ((x : ℝ) ^ 4)) p g = D M p g α := by
  rw [pair_eq_shift _ _ hp hg]
  unfold D
  refine sum_congr (filter_congr fun x hx => ?_) fun _ _ => phase_diff _ _ _
  have hx' := (mem_Icc.mp hx).1
  rw [mem_Icc, and_iff_right (by omega : 1 ≤ x + g * p)]

def V (M L : ℕ) (P : Finset ℕ) (α : ℝ) :=
  ∑ g ∈ Icc 1 (M / L), ‖∑ p ∈ P, D M p g α‖ ^ 2

/-- Formula (3) on the full interval with the exact harmonic denominator.
No estimate for the distribution of primes is used here. -/
theorem weyl_three (M : ℕ) (α : ℝ) {L : ℕ} {P : Finset ℕ} {H : ℝ}
    (hL : 0 < L) (hp : ∀ p ∈ P, L ≤ p)
    (hH : H = ∑ p ∈ P, (1 : ℝ) / p) (hpos : 0 < H) :
    ‖F M α‖ ^ 4 ≤ 8 / H ^ 2 * ((P.card : ℝ) ^ 2 * (M : ℝ) ^ 2 +
      ((M / L : ℕ) : ℝ) * V M L P α) := by
  have eqV : V M L P α = ∑ g ∈ Icc 1 (M / L),
      ‖∑ p ∈ P, pairSum (Icc 1 M) (fun x => phase α ((x : ℝ) ^ 4)) p g‖ ^ 2 := by
    refine sum_congr rfl fun g hg => ?_
    congr 2
    exact sum_congr rfl fun p h =>
      (pair_eq_D M α (hL.trans_le (hp p h)) (mem_Icc.mp hg).1).symm
  rw [eqV]
  have he := pair_average (s := Icc 1 M) (G := Icc 1 (M / L))
    (fun x => phase α ((x : ℝ) ^ 4)) (fun _ _ => phase_norm _ _)
    (fun p h => hL.trans_le (hp p h))
    (fun p h _ hi _ _ hji he => (shift_quotient hL (hp p h) (mem_Icc.mp hi).2 hji he).1)
    hH hpos
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, F] using he

/-- Dyadic version in the notation needed for the subsequent integral estimate.
The sole prime-distribution input for the asymptotic form is a lower bound on H. -/
theorem dyadic_three (M : ℕ) (α : ℝ) {L : ℕ} {P : Finset ℕ} {H : ℝ}
    (hL : 0 < L) (hP : P ⊆ Icc L (2 * L))
    (hH : H = ∑ p ∈ P, (1 : ℝ) / p) (hpos : 0 < H) :
    ‖F M α‖ ^ 4 ≤ 32 / H ^ 2 * ((L : ℝ) ^ 2 * (M : ℝ) ^ 2 +
      ((M / L : ℕ) : ℝ) * V M L P α) := by
  have hc : P.card ≤ 2 * L := by
    refine (card_le_card hP).trans ?_
    rw [Nat.card_Icc]
    omega
  have hc' : (P.card : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hc
  have hv : 0 ≤ V M L P α := sum_nonneg fun _ _ => sq_nonneg _
  refine (weyl_three M α hL (fun _ h => (mem_Icc.mp (hP h)).1) hH hpos).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc' 2) (sq_nonneg (M : ℝ)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (M / L)) hv]

end Quartic.WeylShift
