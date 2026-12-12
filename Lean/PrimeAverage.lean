import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite averaging in (3). The modulus set P need only contain positive integers.
In the manuscript the harmonic weight is estimated separately using primes.
The letter H here denotes that weight, not the later fourth-moment sum.
-/

set_option autoImplicit false

open Finset
open scoped ComplexConjugate

namespace Quartic.PrimeAverage

theorem complex_sum_sq {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s z) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖z i‖))

/-- The first Cauchy inequality uses all p residue classes, including empty ones. -/
theorem residue_bound {p : ℕ} (hp : 0 < p) {F : ℂ}
    (z : Fin p → ℂ) (hz : ∑ r, z r = F) :
    (1 : ℝ) / p * ‖F‖ ^ 2 ≤ ∑ r, ‖z r‖ ^ 2 := by
  rw [← hz, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : (0 : ℝ) < p),
    mul_comm]
  simpa only [card_univ, Fintype.card_fin] using complex_sum_sq univ z

/-- Average the residue bounds, interchange the finite sums, and apply
Cauchy again in g. The shift contribution D is indexed by p and then g. -/
theorem equation_three {P G : Finset ℕ} {M H : ℝ} {F : ℂ}
    (z : (p : ℕ) → Fin p → ℂ) (D : ℕ → ℕ → ℂ)
    (hp : ∀ p ∈ P, 0 < p) (hz : ∀ p ∈ P, ∑ r, z p r = F)
    (hD : ∀ p ∈ P, ∑ r, ‖z p r‖ ^ 2 = M + 2 * (∑ g ∈ G, D p g).re)
    (hH : H = ∑ p ∈ P, (1 : ℝ) / p) (hpos : 0 < H) :
    ‖F‖ ^ 4 ≤ 8 / H ^ 2 * ((P.card : ℝ) ^ 2 * M ^ 2 +
      (G.card : ℝ) * ∑ g ∈ G, ‖∑ p ∈ P, D p g‖ ^ 2) := by
  have hsum : H * ‖F‖ ^ 2 ≤ (P.card : ℝ) * M + 2 * ‖∑ g ∈ G, ∑ p ∈ P, D p g‖ := by
    calc
      _ = ∑ p ∈ P, (1 : ℝ) / p * ‖F‖ ^ 2 := by rw [hH, sum_mul]
      _ ≤ ∑ p ∈ P, (M + 2 * (∑ g ∈ G, D p g).re) := by
        refine sum_le_sum fun p h => ?_
        rw [← hD p h]
        exact residue_bound (hp p h) (z p) (hz p h)
      _ = (P.card : ℝ) * M + 2 * (∑ g ∈ G, ∑ p ∈ P, D p g).re := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum, sum_comm]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
  have hs := pow_le_pow_left₀ (mul_nonneg hpos.le (sq_nonneg _)) hsum 2
  have hc := complex_sum_sq G (fun g => ∑ p ∈ P, D p g)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < H ^ 2)]
  linarith only [hs, hc, sq_nonneg ((P.card : ℝ) * M),
    sq_nonneg ((P.card : ℝ) * M - 2 * ‖∑ g ∈ G, ∑ p ∈ P, D p g‖)]

/-- Expand the norm square on one class of integer indices, keeping the
larger index first in the one-sided correlation. -/
theorem split_pairs (s : Finset ℕ) (a : ℕ → ℂ) :
    ‖∑ i ∈ s, a i‖ ^ 2 = (∑ i ∈ s, ‖a i‖ ^ 2) +
      2 * (∑ i ∈ s, ∑ j ∈ s with j < i, a i * conj (a j)).re := by
  have hnorm (u : ℂ) : ‖u‖ ^ 2 = (u * conj u).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsplit (i j : ℕ) : (a i * conj (a j)).re =
      (if i = j then ‖a i‖ ^ 2 else 0) +
      (if j < i then (a i * conj (a j)).re else 0) +
      (if i < j then (a j * conj (a i)).re else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
      simp only [zero_add, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · subst j
      simp only [ite_true, lt_irrefl, ite_false, add_zero, hnorm]
    · rw [ite_eq_right h.ne', ite_eq_left h, ite_eq_right (not_lt.mpr h.le), zero_add, add_zero]
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, if i = j then ‖a i‖ ^ 2 else 0) =
      ∑ i ∈ s, ‖a i‖ ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    simp [hi]
  have hswap : (∑ i ∈ s, ∑ j ∈ s, if i < j then (a j * conj (a i)).re else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if j < i then (a i * conj (a j)).re else 0 := by
    rw [sum_comm]
  rw [hnorm, map_sum, sum_mul]
  simp_rw [mul_sum, Complex.re_sum]
  have hstep := sum_congr (s₁ := s) rfl fun i _ =>
    sum_congr (s₁ := s) rfl fun j _ => hsplit i j
  rw [hstep]
  simp_rw [sum_add_distrib]
  rw [hdiag, hswap]
  simp_rw [sum_filter]
  ring

/-- With unit-modulus coefficients the full diagonal counts the indices.
Only the off-diagonal terms still need reindexing by shifts. -/
theorem class_energy {p : ℕ} (s : Fin p → Finset ℕ) (a : ℕ → ℂ)
    (hunit : ∀ r, ∀ i ∈ s r, ‖a i‖ = 1) :
    (∑ r, ‖∑ i ∈ s r, a i‖ ^ 2) = (∑ r, ((s r).card : ℝ)) +
      2 * (∑ r, ∑ i ∈ s r, ∑ j ∈ s r with j < i, a i * conj (a j)).re := by
  have hdiag (r : Fin p) : (∑ i ∈ s r, ‖a i‖ ^ 2) = ((s r).card : ℝ) := by
    calc
      _ = ∑ _i ∈ s r, (1 : ℝ) := sum_congr rfl fun i hi => by rw [hunit r i hi, one_pow]
      _ = _ := by simp
  simp_rw [split_pairs, hdiag]
  rw [sum_add_distrib, ← mul_sum, ← Complex.re_sum]

/-- Residue partition of an arbitrary finite set of natural numbers. -/
def residueClass (s : Finset ℕ) (p : ℕ) (r : Fin p) : Finset ℕ :=
  s.filter fun i => i % p = r.val

theorem sum_classes {E : Type*} [AddCommMonoid E] (s : Finset ℕ) (a : ℕ → E)
    {p : ℕ} (hp : 0 < p) :
    (∑ r : Fin p, ∑ i ∈ residueClass s p r, a i) = ∑ i ∈ s, a i := by
  simp_rw [residueClass, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (⟨i % p, Nat.mod_lt i hp⟩ : Fin p) (mem_univ _)]
  · exact ite_eq_left rfl
  · exact fun r _ h => ite_eq_right fun e => h (Fin.ext e.symm)

/-- Group the single-sided pairs in each residue class by their shift quotient g. -/
noncomputable def pairSum (s : Finset ℕ) (a : ℕ → ℂ) (p g : ℕ) : ℂ :=
  ∑ r : Fin p, ∑ i ∈ residueClass s p r, ∑ j ∈ residueClass s p r with j < i,
    if (i - j) / p = g then a i * conj (a j) else 0

/-- Concrete form of (3) with a residue partition and coefficients of norm one.
G need only cover the positive shift quotients occurring in s. -/
theorem pair_average {P G s : Finset ℕ} {H : ℝ} (a : ℕ → ℂ)
    (hunit : ∀ i ∈ s, ‖a i‖ = 1) (hp : ∀ p ∈ P, 0 < p)
    (hG : ∀ p ∈ P, ∀ i ∈ s, ∀ j ∈ s, j < i → i % p = j % p → (i - j) / p ∈ G)
    (hH : H = ∑ p ∈ P, (1 : ℝ) / p) (hpos : 0 < H) :
    ‖∑ i ∈ s, a i‖ ^ 4 ≤ 8 / H ^ 2 * ((P.card : ℝ) ^ 2 * (s.card : ℝ) ^ 2 +
      (G.card : ℝ) * ∑ g ∈ G, ‖∑ p ∈ P, pairSum s a p g‖ ^ 2) := by
  refine equation_three (fun p r => ∑ i ∈ residueClass s p r, a i) (pairSum s a) hp
    (fun p h => sum_classes s a (hp p h)) ?_ hH hpos
  intro p h
  have hc : (∑ r : Fin p, ((residueClass s p r).card : ℝ)) = (s.card : ℝ) := by
    simpa using sum_classes s (fun _ => (1 : ℝ)) (hp p h)
  rw [class_energy (residueClass s p) a
    (fun _ i hi => hunit i (mem_filter.mp hi).1), hc]
  congr 3
  unfold pairSum
  rw [sum_comm (s := G)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm (s := G)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := G)]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
  obtain ⟨hj', hji⟩ := mem_filter.mp hj
  obtain ⟨hj₁, hj₂⟩ := mem_filter.mp hj'
  have hm := hG p h i hi₁ j hj₁ hji (hi₂.trans hj₂.symm)
  simp [hm]

/-- For p ≥ L and indices up to M, the required quotient belongs to
[1, M / L] and recovers the larger index exactly. -/
theorem shift_quotient {L M p i j : ℕ} (hL : 0 < L) (hp : L ≤ p)
    (hi : i ≤ M) (hji : j < i) (he : i % p = j % p) :
    (i - j) / p ∈ Icc 1 (M / L) ∧ j + (i - j) / p * p = i := by
  have hd : p ∣ i - j := (Nat.modEq_iff_dvd' hji.le).mp he.symm
  refine ⟨mem_Icc.mpr ⟨?_, Nat.div_le_div ((Nat.sub_le i j).trans hi) hp hL.ne'⟩, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hji) hd) (hL.trans_le hp)
  · rw [Nat.div_mul_cancel hd, Nat.add_sub_of_le hji.le]

end Quartic.PrimeAverage
