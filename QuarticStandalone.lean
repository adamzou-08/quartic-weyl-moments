/-
The eighth moment of a quartic Weyl sum via projective incidence.
Single-file review edition. Lean 4.36.0. Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
AI-assisted research draft, 12 December 2026.
Inspect Quartic.Moment.eighth_moment and Quartic.Moment.sixth_moment.
The two independent intermediate statements are Quartic.Moment.uniform_four
and Quartic.PropThree.uniform_cubic. For modular sources, the license
notice for the adaptation of Mathlib's Bertrand argument and verification
logs see Quartic-Review.zip. No additional project imports are required.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Cast.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Group.Int.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Int.Interval


/- File Absorb.lean -/
section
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
end


/- File Layer.lean -/
section
/-! The finite layer reduction of Proposition 3. No bound on congruence
counts is taken as input. The parameter b may remove arbitrary prime powers.
On the zero layer the proof allows every g, without dividing by L. -/

set_option autoImplicit false
open Finset
namespace Quartic.Layer

/-- Even g=0 is allowed, since nonnegative integers have distinct squares. -/
theorem unique {c l : ℤ} {g k : ℕ} (hl : l ≠ 0)
    (hg : c + (g : ℤ)^2*l = 0) (hk : c + (k : ℤ)^2*l = 0) : g = k := by
  have e : ((g : ℤ) - k) * ((g : ℤ) + k) * l = 0 := by linarith only [hg, hk]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hl) with h | h <;> omega

/-- Indicator for a point on a prescribed linear level satisfying a
weakened cubic congruence. -/
def hit (c l t : ℤ) (d : ℕ) : ℕ := if l = t ∧ (d : ℤ) ∣ c then 1 else 0

/-- A nonzero level uses at most one shift and is charged to its own
absolute value. A zero level with c=0 is charged once at each n. -/
theorem pointwise (c l : ℤ) (G : Finset ℕ) (T : ℕ) (b : ℕ → ℕ)
    (hg : G.card ≤ T) (hl : l.natAbs ≤ T) (hb : ∀ n ∈ Icc 1 T, b n ∣ n) :
    (G.filter fun g : ℕ => c + (g : ℤ)^2*l = 0).card ≤
      ∑ n ∈ Icc 1 T, (hit c l n (b n) + hit c l (-(n : ℤ)) (b n) + hit c l 0 (b n)) := by
  let f := fun n : ℕ => hit c l n (b n) + hit c l (-(n : ℤ)) (b n) + hit c l 0 (b n)
  by_cases hx : ∃ g ∈ G, c + (g : ℤ)^2*l = 0
  · obtain ⟨g, _, sol⟩ := hx
    by_cases hz : l = 0
    · have hc : c = 0 := by simpa [hz] using sol
      apply (card_filter_le _ _).trans
      apply hg.trans
      calc
        T = ∑ _n ∈ Icc 1 T, (1 : ℕ) := by simp
        _ ≤ ∑ n ∈ Icc 1 T, f n := by
          apply sum_le_sum
          intro n _
          apply le_trans (b := hit c l 0 (b n))
          · simp [hit, hz, hc]
          exact Nat.le_add_left _ _
    · have h1 : (G.filter fun k : ℕ => c + (k : ℤ)^2*l = 0).card ≤ 1 :=
        card_le_one.mpr fun _ hi _ hj => unique hz (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have hn : l.natAbs ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, hl⟩
      have hd : (b l.natAbs : ℤ) ∣ l := Int.natCast_dvd.mpr (hb _ hn)
      have hc : (b l.natAbs : ℤ) ∣ c := by
        rw [show c = -((g : ℤ)^2*l) by omega]
        exact Int.dvd_neg.mpr (dvd_mul_of_dvd_right hd _)
      refine h1.trans (le_trans ?_ (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hn))
      rcases Int.natAbs_eq l with e | e
      · have h : hit c l l.natAbs (b l.natAbs) = 1 := ite_eq_left ⟨e,hc⟩
        unfold f
        rw [h]
        omega
      · have h : hit c l (-(l.natAbs : ℤ)) (b l.natAbs) = 1 := ite_eq_left ⟨e,hc⟩
        unfold f
        rw [h]
        omega
  · rw [card_filter_eq_zero_iff.mpr (fun g h e => hx ⟨g,h,e⟩)]
    exact Nat.zero_le _

variable {α : Type*}

def level (Z : Finset α) (C L : α → ℤ) (t : ℤ) (d : ℕ) : ℕ :=
  (Z.filter fun z => L z = t ∧ (d : ℤ) ∣ C z).card

/-- The actual count of all ordered (z,g) solving the cubic equation is
bounded by three congruence counts at each n. A repeated modulus b n
is used with its full multiplicity. -/
theorem three_levels (Z : Finset α) (G : Finset ℕ) (C L : α → ℤ) (T : ℕ) (b : ℕ → ℕ)
    (hg : G.card ≤ T) (hl : ∀ z ∈ Z, (L z).natAbs ≤ T) (hb : ∀ n ∈ Icc 1 T, b n ∣ n) :
    ((Z ×ˢ G).filter fun q => C q.1 + (q.2 : ℤ)^2 * L q.1 = 0).card ≤
      ∑ n ∈ Icc 1 T, (level Z C L n (b n) + level Z C L (-(n : ℤ)) (b n)
        + level Z C L 0 (b n)) := by
  rw [card_filter, sum_product]
  simp_rw [← card_filter]
  apply (sum_le_sum fun z hz => pointwise (C z) (L z) G T b hg (hl z hz) hb).trans
  rw [sum_comm]
  apply le_of_eq
  simp only [sum_add_distrib, level, card_filter, hit]

/-- Product of distinct primes dividing n but not E. This is the modulus
of the squarefree route, including the possibility of an empty product. -/
def goodRad (n E : ℕ) : ℕ := ∏ p ∈ n.primeFactors with ¬ p ∣ E, p

theorem goodRad_spec (n E : ℕ) :
    goodRad n E ∣ n ∧ Squarefree (goodRad n E) ∧ (goodRad n E).Coprime E ∧
      (goodRad n E).primeFactors = n.primeFactors.filter (fun p => ¬ p ∣ E) := by
  have h : goodRad n E ∣ ∏ p ∈ n.primeFactors, p :=
    prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (filter_subset _ _)
  refine ⟨h.trans (Nat.prod_primeFactors_dvd n),
    (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd h, ?_, ?_⟩
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨hpn,hpe⟩ := mem_filter.mp hp
    exact (Nat.prime_of_mem_primeFactors hpn).coprime_iff_not_dvd.mpr hpe
  · apply Nat.primeFactors_prod
    exact fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

theorem goodRad_bounds {n : ℕ} (hn : 0 < n) (E : ℕ) :
    1 ≤ goodRad n E ∧ goodRad n E ≤ n :=
  ⟨Nat.pos_of_ne_zero (goodRad_spec n E).2.1.ne_zero,
    Nat.le_of_dvd hn (goodRad_spec n E).1⟩

/-- Specialization to the squarefree route. No hypothesis on the
modulus is required, including for levels with only excluded primes. -/
theorem squarefree_layers (Z : Finset α) (G : Finset ℕ) (C L : α → ℤ) (T E : ℕ)
    (hg : G.card ≤ T) (hl : ∀ z ∈ Z, (L z).natAbs ≤ T) :
    ((Z ×ˢ G).filter fun q => C q.1 + (q.2 : ℤ)^2 * L q.1 = 0).card ≤
      ∑ n ∈ Icc 1 T, (level Z C L n (goodRad n E) + level Z C L (-(n : ℤ)) (goodRad n E)
        + level Z C L 0 (goodRad n E)) :=
  three_levels Z G C L T (fun n => goodRad n E) hg hl (fun n _ => (goodRad_spec n E).1)

end Quartic.Layer
end


/- File BoxCost.lean -/
section
/-! Divisor cost of the rectangular majorant and summation over slices.
The finite sum is unnormalised except for the factor 1 / b². -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset
noncomputable section
namespace Quartic.BoxCost

def cost (b : ℕ) (X Y Z : ℝ) : ℝ :=
  (∑ d ∈ b.divisors, (d : ℝ) * (X + b / (d : ℝ)) *
    (Y + b / (d : ℝ)) * (Z + b / (d : ℝ))) / (b : ℝ)^2

theorem oneDivisor {b d X Y Z : ℝ} (hd : 1 ≤ d) (hdb : d ≤ b)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z) :
    d * (X + b/d) * (Y + b/d) * (Z + b/d) / b^2 ≤
      4 * (X*Y*Z) / b + X + Y + Z + b := by
  have hb : 0 < b := lt_of_lt_of_le (by linarith : 0 < d) hdb
  have hd0 : 0 < d := by linarith
  have hxy : X * Y ≤ X * Y * Z := le_mul_of_one_le_right (by positivity) hz
  have hxz : X * Z ≤ X * Y * Z := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hy) (by positivity)
  have hyz : Y * Z ≤ X * Y * Z := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hx
  have hvol : d * (X*Y*Z) / b^2 ≤ X*Y*Z / b := by
    calc
      _ ≤ b * (X*Y*Z) / b^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdb (by positivity)) (by positivity)
      _ = _ := by field_simp
  have hpair : (X*Y + X*Z + Y*Z) / b ≤ 3 * (X*Y*Z) / b :=
    div_le_div_of_nonneg_right (by linarith) hb.le
  have hsum : (X+Y+Z) / d ≤ X+Y+Z := div_le_self (by positivity) hd
  have hlast : b / d^2 ≤ b := div_le_self hb.le (one_le_pow₀ hd)
  calc
    _ = d * (X*Y*Z) / b^2 + (X*Y + X*Z + Y*Z) / b + (X+Y+Z) / d + b / d^2 := by
      field_simp
      ring
    _ ≤ X*Y*Z/b + 3 * (X*Y*Z)/b + (X+Y+Z) + b :=
      add_le_add (add_le_add (add_le_add hvol hpair) hsum) hlast
    _ = _ := by ring

theorem divisorCost {b : ℕ} (hb : 0 < b) {X Y Z : ℝ}
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z) :
    cost b X Y Z ≤ (b.divisors.card : ℝ) * (4 * (X*Y*Z) / b + X + Y + Z + b) := by
  unfold cost
  rw [div_eq_mul_inv, sum_mul]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul _ _)
  intro d h
  have hpos := Nat.pos_of_mem_divisors h
  have hle := Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors h)
  rw [← div_eq_mul_inv]
  exact oneDivisor (by exact_mod_cast hpos) (by exact_mod_cast hle) hx hy hz

/-- The index set can contain both signs of each nonzero level, or copies of
an auxiliary modulus. The cardinal bound is kept separate from the reciprocal sum. -/
theorem sliceCost {ι : Type*} (A : Finset ι) (b : ι → ℕ) {T D K X Y Z : ℝ}
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hb : ∀ t ∈ A, 0 < b t) (ht : ∀ t ∈ A, (b t : ℝ) ≤ T)
    (hd : 0 ≤ D) (hτ : ∀ t ∈ A, ((b t).divisors.card : ℝ) ≤ D)
    (hk : ∑ t ∈ A, (1 : ℝ) / b t ≤ K) :
    ∑ t ∈ A, cost (b t) X Y Z ≤
      D * (4 * (X*Y*Z) * K + A.card * (X+Y+Z+T)) := by
  have row (t : ι) (ha : t ∈ A) :
      cost (b t) X Y Z ≤ D * (4 * (X*Y*Z) * (1 / (b t : ℝ)) + (X+Y+Z+T)) := by
    refine (divisorCost (hb t ha) hx hy hz).trans ?_
    refine mul_le_mul (hτ t ha) ?_ (by positivity) hd
    calc
      _ ≤ 4 * (X*Y*Z) / (b t : ℝ) + X + Y + Z + T := add_le_add_right (ht t ha) _
      _ = _ := by ring
  apply (sum_le_sum row).trans
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity)) le_rfl) hd

theorem pairedCost {ι : Type*} (A : Finset ι) (b : ι → ℕ) {T D K X Y Z : ℝ}
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hb : ∀ t ∈ A, 0 < b t) (ht : ∀ t ∈ A, (b t : ℝ) ≤ T)
    (hd : 0 ≤ D) (hτ : ∀ t ∈ A, ((b t).divisors.card : ℝ) ≤ D)
    (hk : ∑ t ∈ A, (1 : ℝ) / b t ≤ K)
    (ha : (A.card : ℝ) ≤ 2*T) (hX : X ≤ T) (hY : Y ≤ T) (hZ : Z ≤ T) :
    ∑ t ∈ A, cost (b t) X Y Z ≤ D * (4 * (X*Y*Z) * K + 8 * T^2) := by
  have hT : 0 < T := by linarith
  refine (sliceCost A b hx hy hz hb ht hd hτ hk).trans (mul_le_mul_of_nonneg_left ?_ hd)
  refine add_le_add le_rfl ?_
  calc
    _ ≤ 2 * T * (4 * T) :=
      mul_le_mul ha (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Grouping over a finite codomain retains even repeated moduli. -/
theorem fibreReciprocal {ι : Type*} (A : Finset ι) (B : Finset ℕ) (b : ι → ℕ)
    {L : ℝ} (hm : ∀ t ∈ A, b t ∈ B)
    (hf : ∀ u ∈ B, ((A.filter fun t => b t = u).card : ℝ) ≤ L) :
    ∑ t ∈ A, (1 : ℝ) / b t ≤ L * ∑ u ∈ B, (1 : ℝ) / u := by
  rw [← sum_fiberwise_of_maps_to' hm (fun u : ℕ => (1 : ℝ) / u), mul_sum]
  apply sum_le_sum
  intro u hu
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hf u hu) (by positivity)

/-- A dyadic estimate avoiding an asymptotic hypothesis on the harmonic sum. -/
theorem dyadicHarmonic (k : ℕ) :
    ∑ u ∈ Icc 1 (2^k : ℕ), (1 : ℝ) / u ≤ k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m := (2:ℕ)^k
    have hm : 0 < m := by unfold m; positivity
    have step : Icc 1 (2^(k+1) : ℕ) = Icc 1 m ∪ Icc (m+1) (2*m) := by
      ext t
      rw [pow_succ, mul_comm]
      change t ∈ Icc 1 (2*m) ↔ _
      simp only [mem_Icc, mem_union]
      omega
    have sep : Disjoint (Icc 1 m) (Icc (m+1) (2*m)) := by
      apply disjoint_left.mpr
      intro t h₁ h₂
      have a := (mem_Icc.mp h₁).2
      have b := (mem_Icc.mp h₂).1
      omega
    have tail : ∑ u ∈ Icc (m+1) (2*m), (1 : ℝ) / u ≤ 1 := by
      calc
        _ ≤ ∑ _u ∈ Icc (m+1) (2*m), (1 : ℝ) / m := by
          apply sum_le_sum
          intro u hu
          have le : m ≤ u := (Nat.le_succ _).trans (mem_Icc.mp hu).1
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)
        _ = 1 := by
          have hc : (Icc (m+1) (2*m)).card = m := by rw [Nat.card_Icc]; omega
          rw [sum_const, hc, nsmul_eq_mul]
          field_simp
    rw [step, sum_union sep, Nat.cast_succ]
    exact add_le_add ih tail

/-- With 1 ≤ b(t) ≤ T ≤ 2^k, a maximum fibre size L gives L(k+1). -/
theorem harmonicFromFibres {ι : Type*} (A : Finset ι) (b : ι → ℕ)
    {T k : ℕ} {L : ℝ} (hm : ∀ t ∈ A, b t ∈ Icc 1 T)
    (hl : 0 ≤ L) (hf : ∀ u ∈ Icc 1 T, ((A.filter fun t => b t = u).card : ℝ) ≤ L)
    (hk : T ≤ 2^k) :
    ∑ t ∈ A, (1 : ℝ) / b t ≤ L * (k + 1) := by
  refine (fibreReciprocal A _ b hm hf).trans (mul_le_mul_of_nonneg_left ?_ hl)
  refine le_trans ?_ (dyadicHarmonic k)
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    exact mem_Icc.mpr ⟨(mem_Icc.mp hu).1, (mem_Icc.mp hu).2.trans hk⟩
  · intro u _ _
    positivity

/-- Explicit bound for the list of divisors b(n) at the positive indices
1,...,T. All requirements on the size of the reciprocal sum are discharged. -/
theorem levelCost (b : ℕ → ℕ) {T k : ℕ} {D L X Y Z : ℝ}
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hX : X ≤ T) (hY : Y ≤ T) (hZ : Z ≤ T)
    (hb : ∀ n ∈ Icc 1 T, b n ∣ n)
    (hd : 0 ≤ D) (hτ : ∀ n ∈ Icc 1 T, ((b n).divisors.card : ℝ) ≤ D)
    (hl : 0 ≤ L) (hf : ∀ u ∈ Icc 1 T, (((Icc 1 T).filter fun n => b n = u).card : ℝ) ≤ L)
    (hk : T ≤ 2^k) :
    ∑ n ∈ Icc 1 T, cost (b n) X Y Z ≤
      D * (4 * (X*Y*Z) * L * (k+1) + 4 * (T : ℝ)^2) := by
  have hm (n : ℕ) (hn : n ∈ Icc 1 T) : b n ∈ Icc 1 T := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hb n hn) h₁, (Nat.le_of_dvd h₁ (hb n hn)).trans h₂⟩
  have hp (n : ℕ) (hn : n ∈ Icc 1 T) : 0 < b n := (mem_Icc.mp (hm n hn)).1
  have ht (n : ℕ) (hn : n ∈ Icc 1 T) : (b n : ℝ) ≤ T := by
    exact_mod_cast (mem_Icc.mp (hm n hn)).2
  have hs := harmonicFromFibres _ _ hm hl hf hk
  refine (sliceCost _ b hx hy hz hp ht hd hτ hs).trans (mul_le_mul_of_nonneg_left ?_ hd)
  have hc : (Icc 1 T).card = T := by rw [Nat.card_Icc]; omega
  rw [hc, ← mul_assoc (4 * (X*Y*Z)) L]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ (T : ℝ) * (4 * T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end Quartic.BoxCost
end
end


/- File ShiftSupport.lean -/
section
/-! Finite frequency counts for the prime-shift reduction. Take P to be
the primes of the chosen interval. The counting identities hold for any P.
The Fourier integral interpretation is not part of this file. -/
set_option autoImplicit false
open Finset
namespace Quartic.ShiftSupport

/-- Terms (p,x) of S_g, with 1 ≤ x and x + gp ≤ M. -/
def terms (M g : ℕ) (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ range (M+1)).filter fun u => 1 ≤ u.2 ∧ u.2 + g*u.1 ≤ M

def freq (g : ℕ) (u : ℕ × ℕ) : ℤ :=
  ((u.2 : ℤ) + (g : ℤ)*u.1)^4 - (u.2 : ℤ)^4

def mult (M g : ℕ) (P : Finset ℕ) (m : ℤ) : ℕ :=
  ((terms M g P).filter fun v => freq g v = m).card

/-- Ordered pairs of terms with frequency difference n, counted with multiplicities. -/
def coeff (M g : ℕ) (P : Finset ℕ) (n : ℤ) : ℕ :=
  ∑ u ∈ terms M g P, ((terms M g P).filter fun v => freq g u - freq g v = n).card

theorem freq_dvd (g : ℕ) (u : ℕ × ℕ) : (g : ℤ) ∣ freq g u := by
  let x : ℤ := u.2
  let p : ℤ := u.1
  refine ⟨p * (4*x^3 + 6*x^2*g*p + 4*x*(g*p)^2 + (g*p)^3), ?_⟩
  unfold freq
  dsimp only [x,p]
  ring

theorem support (M g : ℕ) (P : Finset ℕ) (n : ℤ) (h : coeff M g P n ≠ 0) :
    (g : ℤ) ∣ n := by
  by_contra bad
  apply h
  unfold coeff
  refine sum_eq_zero fun u _ => card_filter_eq_zero_iff.mpr ?_
  intro v _ eq
  apply bad
  rw [← eq]
  obtain ⟨a, ha⟩ := freq_dvd g u
  obtain ⟨b, hb⟩ := freq_dvd g v
  exact ⟨a-b, by rw [ha, hb, mul_sub]⟩

theorem zero_count (M g : ℕ) (P : Finset ℕ) :
    coeff M g P 0 = ∑ u ∈ terms M g P, mult M g P (freq g u) := by
  unfold coeff mult
  refine sum_congr rfl fun u _ => ?_
  simp_rw [sub_eq_zero, eq_comm (a := freq g u)]

theorem zero_energy (M g : ℕ) (P : Finset ℕ) :
    coeff M g P 0 = ∑ m ∈ (terms M g P).image (freq g), (mult M g P m)^2 := by
  rw [zero_count, sum_comp]
  simp [mult, sq]

theorem zero_bound (M g : ℕ) (P : Finset ℕ) (K : ℕ)
    (h : ∀ m ∈ (terms M g P).image (freq g), mult M g P m ≤ K) :
    coeff M g P 0 ≤ P.card * M * K := by
  rw [zero_count]
  have hcard : (terms M g P).card ≤ P.card * M := by
    have hs : terms M g P ⊆ P ×ˢ (range (M+1)).erase 0 := by
      intro u hu
      obtain ⟨hp, hx⟩ := mem_filter.mp hu
      exact mem_product.mpr ⟨(mem_product.mp hp).1,
        mem_erase.mpr ⟨by omega, (mem_product.mp hp).2⟩⟩
    simpa using card_le_card hs
  calc
    _ ≤ ∑ _u ∈ terms M g P, K := sum_le_sum fun u hu => h _ (mem_image_of_mem _ hu)
    _ = (terms M g P).card * K := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- A positive shift gives a strictly increasing quartic difference. -/
theorem freq_strict {g p : ℕ} (hg : 0 < g) (hp : 0 < p) :
    StrictMono (fun x : ℕ => freq g (p,x)) := by
  intro x y hxy
  let t : ℤ := (g : ℤ)*p
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 < (y : ℤ) - x := sub_pos.mpr (Nat.cast_lt.mpr hxy)
  apply sub_pos.mp
  rw [show freq g (p,y) - freq g (p,x) =
      ((y : ℤ)-x)*t*(4*((x : ℤ)^2 + x*y + (y : ℤ)^2) + 6*t*(x+y) + 4*t^2) by
    dsimp [freq,t]
    ring]
  positivity

theorem freq_pos {g : ℕ} {u : ℕ × ℕ} (hg : 0 < g) (hp : 0 < u.1) :
    0 < freq g u := by
  have hh : 0 < freq g (u.1,0) := by
    simp only [freq, Nat.cast_zero, zero_add, zero_pow (by decide : 4 ≠ 0), sub_zero]
    positivity
  exact lt_of_lt_of_le hh ((freq_strict hg hp).monotone (Nat.zero_le u.2))

/-- For fixed g, the first coordinate p injects each fibre into the divisors of |m|. -/
theorem mult_divisors (M g : ℕ) (P : Finset ℕ) (hg : 0 < g)
    (hp : ∀ p ∈ P, 0 < p) (m : ℤ) :
    mult M g P m ≤ m.natAbs.divisors.card := by
  have hpos (u : ℕ × ℕ) (hu : u ∈ terms M g P) : 0 < u.1 :=
    hp _ (mem_product.mp (mem_filter.mp hu).1).1
  unfold mult
  apply card_le_card_of_injOn Prod.fst
  · intro u hu
    obtain ⟨ht, he⟩ := mem_filter.mp hu
    rw [← he]
    refine Nat.mem_divisors.mpr ⟨?_, mt Int.natAbs_eq_zero.mp (freq_pos hg (hpos u ht)).ne'⟩
    have hd : (u.1 : ℤ) ∣ freq g u := by
      simpa only [freq, mul_comm (u.1 : ℤ) (g : ℤ)] using freq_dvd u.1 (g,u.2)
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  · rintro ⟨p,x⟩ hu ⟨q,y⟩ hv (he : p = q)
    subst q
    have h := (freq_strict hg (hpos _ (mem_filter.mp hu).1)).injective
    exact Prod.ext rfl (h ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))

theorem zero_divisor_bound (M g : ℕ) (P : Finset ℕ) (hg : 0 < g)
    (hp : ∀ p ∈ P, 0 < p) :
    coeff M g P 0 ≤ P.card * M *
      ((terms M g P).image (freq g)).sup (fun m => m.natAbs.divisors.card) := by
  apply zero_bound
  intro m hm
  exact (mult_divisors M g P hg hp m).trans (le_sup (f := fun m : ℤ => m.natAbs.divisors.card) hm)

/-- Maximum divisor count up to the ambient quartic height. -/
def tauCap (M : ℕ) := (range (M^4+1)).sup fun n => n.divisors.card

theorem zero_uniform (M g : ℕ) (P : Finset ℕ) (hg : 0 < g)
    (hp : ∀ p ∈ P, 0 < p) :
    coeff M g P 0 ≤ P.card * M * tauCap M := by
  apply zero_bound
  intro m hm
  apply (mult_divisors M g P hg hp m).trans
  apply le_sup (f := fun n : ℕ => n.divisors.card)
  rw [mem_range, Nat.lt_succ_iff]
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
  have hp' := hp _ (mem_product.mp (mem_filter.mp hu).1).1
  have hle : (u.2 : ℤ) + (g : ℤ)*u.1 ≤ (M : ℤ) := by
    exact_mod_cast (mem_filter.mp hu).2.2
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [Int.natCast_natAbs, abs_of_pos (freq_pos hg hp'), Nat.cast_pow]
  exact (sub_le_self _ (by positivity : (0 : ℤ) ≤ (u.2 : ℤ)^4)).trans
    (pow_le_pow_left₀ (by positivity) hle _)

theorem all_zero_uniform (M : ℕ) (P G : Finset ℕ)
    (hg : ∀ g ∈ G, 0 < g) (hp : ∀ p ∈ P, 0 < p) :
    ∑ g ∈ G, coeff M g P 0 ≤ G.card * (P.card * M * tauCap M) := by
  simpa using sum_le_card_nsmul G (fun g => coeff M g P 0)
    (P.card * M * tauCap M) (fun g h => zero_uniform M g P (hg g h) hp)

end Quartic.ShiftSupport
end


/- File Coeff.lean -/
section
set_option autoImplicit false

namespace Quartic.Tuple

/-- Signed coefficients associated to an ordered pair of prime pairs. -/
def coeff (p : (ℕ × ℕ) × (ℕ × ℕ)) : Fin 4 → ℤ :=
  ![(p.1.1 : ℤ), (p.1.2 : ℤ), -(p.2.1 : ℤ), -(p.2.2 : ℤ)]

end Quartic.Tuple
end


/- File DyadicPrimes.lean -/
section
/-
The central binomial coefficient estimate adapts the argument of
Mathlib.NumberTheory.Bertrand (Patrick Stevens and Bolton Bailey).
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





/-! An effective lower bound for the sum of reciprocals of primes in [P, 2P]. -/
set_option autoImplicit false
open Finset
namespace Quartic.DyadicPrimes

/-- Retain all primes in the dyadic interval when bounding the central binomial
coefficient. A factor of at most 2n for each of these primes suffices. -/
private theorem binomial (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^((2*n).sqrt) * 4^(2*n/3) *
      (2*n)^((Icc n (2*n)).filter Nat.Prime).card := by
  let S := (range (2*n/3+1)).filter Nat.Prime
  let T := (Icc n (2*n)).filter Nat.Prime
  let f := fun p => p ^ n.centralBinom.factorization p
  have hd : Disjoint S T := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have := mem_range.mp (mem_filter.mp hp).1
    have := (mem_Icc.mp (mem_filter.mp hq).1).1
    omega
  have hprod : (∏ p ∈ S ∪ T, f p) = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    apply prod_subset
    · intro p hp
      simp only [S, T, mem_union, mem_filter, mem_range, mem_Icc] at hp
      exact mem_range.mpr (by omega)
    intro p hp hno
    have hp' := mem_range.mp hp
    dsimp only [f]
    by_cases hprim : Nat.Prime p
    · have h₁ : ¬ p < 2*n/3+1 :=
        fun h => hno (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr h, hprim⟩)))
      have h₂ : ¬ n ≤ p := fun h =>
        hno (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨h, by omega⟩, hprim⟩)))
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn
        (show p ≤ n by omega) (by omega), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hprim, pow_zero]
  have hfactor (p : ℕ) : f p ≤ 2*n :=
    Nat.pow_factorization_choose_le (by omega)
  have hT : (∏ p ∈ T, f p) ≤ (2*n)^T.card := by
    simpa only [prod_const] using Finset.prod_le_prod (s := T) fun p _ => hfactor p
  rw [prod_union hd] at hprod
  refine hprod.ge.trans (Nat.mul_le_mul ?_ hT)
  rw [← prod_filter_mul_prod_filter_not S (· ≤ (2*n).sqrt)]
  apply Nat.mul_le_mul
  · refine (Finset.prod_le_prod fun p _ => hfactor p).trans ?_
    rw [prod_const]
    apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
    calc
      _ ≤ (Icc 1 (2*n).sqrt).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hs,hp'⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.one_lt.le, hp'⟩
      _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hs,hp'⟩ := mem_filter.mp hp
      refine (pow_right_mono₀ (mem_filter.mp hs).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp'))
    exact prod_le_prod_of_subset_of_one_le (filter_subset _ _)
      fun p hp _ => (mem_filter.mp hp).2.one_lt.le

open Real

/-- Rescaling the analytic inequality from Bertrand's postulate leaves a
positive proportion of the exponent available for the dyadic interval. -/
private theorem error_bound {x : ℝ} (hx : 32768 ≤ x) :
    log x + √(2*x) * log (2*x) ≤ x / 6 * log 4 := by
  have hpos : 0 < x := by linarith
  have ha : 512 ≤ x / 64 := by linarith
  have hb := Real.log_le_log (by positivity) (Bertrand.real_main_inequality ha)
  rw [log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_rpow (by positivity), log_rpow (by positivity)] at hb
  have hs : √(2*x) = 8 * √(2*(x/64)) := by
    apply (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [mul_mul_mul_comm, mul_self_sqrt (by positivity)]
    ring
  have hl : log (2*x) ≤ 2*log (2*(x/64)) := by
    have hh : 2*x ≤ (2*(x/64))^2 := by nlinarith
    have hlog := log_le_log (by positivity) hh
    rw [log_pow, Nat.cast_ofNat] at hlog
    exact hlog
  have hxlog : log x ≤ √(2*x) * log (2*x) := by
    apply (log_le_log hpos (by linarith : x ≤ 2*x)).trans
    exact le_mul_of_one_le_left (log_nonneg (by linarith)) (one_le_sqrt.mpr (by linarith))
  have hmul := mul_le_mul_of_nonneg_left hl (sqrt_nonneg (2*x))
  rw [hs] at hxlog hmul ⊢
  linarith only [hb, log_nonneg (by linarith : 1 ≤ x/64), hxlog, hmul]

/-- A lower bound on the number of primes in [P, 2P], with the logarithm
on the left to avoid dividing by it. -/
theorem count (P : ℕ) (hP : 32768 ≤ P) :
    P / 6 * log 4 ≤ (((Icc P (2*P)).filter Nat.Prime).card : ℝ) * log (2*P) := by
  let T := (Icc P (2*P)).filter Nat.Prime
  have hx : (32768 : ℝ) ≤ P := by exact_mod_cast hP
  have hp : 0 < (P : ℝ) := by linarith
  have h : 4^P < P * ((2*P)^((2*P).sqrt) * 4^(2*P/3) * (2*P)^T.card) :=
    lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom P (by omega))
      (Nat.mul_le_mul_left _ (binomial P (by omega)))
  rw [← @Nat.cast_lt ℝ] at h
  push_cast at h
  have hlog := log_lt_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at hlog
  have hs : ((2*P).sqrt : ℝ) ≤ √(2*(P:ℝ)) := by
    exact_mod_cast Real.nat_sqrt_le_real_sqrt (a := 2*P)
  have hd : (↑(2*P/3 : ℕ) : ℝ) ≤ 2*(P:ℝ)/3 := by
    exact Nat.cast_div_le.trans (by norm_cast)
  have hl₁ := mul_le_mul_of_nonneg_right hs (log_nonneg (by linarith : 1 ≤ 2*(P:ℝ)))
  have hl₂ := mul_le_mul_of_nonneg_right hd (log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  change _ ≤ (T.card : ℝ) * log (2*P)
  linarith only [error_bound hx, hlog, hl₁, hl₂]

/-- Explicit uniform bound for the logarithm times the reciprocal prime sum. -/
theorem explicit (P : ℕ) (hP : 32768 ≤ P) :
    log 4 / 24 ≤ log (P:ℝ) * (∑ p ∈ (Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p) := by
  let T := (Icc P (2*P)).filter Nat.Prime
  have hx : (32768 : ℝ) ≤ P := by exact_mod_cast hP
  have hp : 0 < (P:ℝ) := by linarith
  have hsum : (T.card : ℝ) ≤ 2*P * (∑ p ∈ T, (1:ℝ)/p) := by
    calc
      _ = ∑ _p ∈ T, (1:ℝ) := by simp
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp'
        obtain ⟨hmem,hpr⟩ := mem_filter.mp hp'
        have hpos : (0:ℝ) < p := by exact_mod_cast hpr.pos
        rw [← mul_div_assoc, mul_one, one_le_div hpos]
        exact_mod_cast (mem_Icc.mp hmem).2
  have hlog : log (2*P) ≤ 2*log (P:ℝ) := by
    have hl := log_le_log (by positivity) (show 2*(P:ℝ) ≤ (P:ℝ)^2 by nlinarith)
    rw [log_pow, Nat.cast_ofNat] at hl
    exact hl
  have hc : P / 6 * log 4 ≤ (T.card : ℝ) * log (2*P) := count P hP
  have hh := mul_le_mul hsum hlog (log_nonneg (by linarith)) (by positivity)
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ (P:ℝ) * (log (P:ℝ) * (∑ p ∈ T, (1:ℝ)/p))
  linarith only [hc, hh]

open Filter

theorem lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop,
    c ≤ Real.log (P:ℝ) * (∑ p ∈ (Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p) := by
  refine ⟨log 4 / 24, div_pos (log_pos (by norm_num)) (by norm_num), ?_⟩
  filter_upwards [eventually_ge_atTop 32768] with P hP
  exact explicit P hP

end Quartic.DyadicPrimes
end


/- File Expansion.lean -/
section
/-! Squarefree expansion of the product majorant for the Gram kernel.
The product over no primes and the divisor sum at b=1 are both included. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Quartic.Expansion

def mask (q : ℕ) (x y z : ℤ) : ℝ :=
  if (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y ∧ (q : ℤ) ∣ z then 1 else 0

theorem primeProductIndicator (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℤ) :
    (∏ p ∈ s, if (p : ℤ) ∣ n then (1 : ℝ) else 0) =
      if ((∏ p ∈ s, p : ℕ) : ℤ) ∣ n then 1 else 0 := by
  by_cases hall : ∀ p ∈ s, (p : ℤ) ∣ n
  · have hd : ((∏ p ∈ s, p : ℕ) : ℤ) ∣ n := by
      rw [Int.natCast_dvd]
      by_cases hn : n.natAbs = 0
      · rw [hn]
        exact dvd_zero _
      · have hsub : s ⊆ n.natAbs.primeFactors := by
          intro p hp
          exact (hs p hp).mem_primeFactors (Int.natCast_dvd.mp (hall p hp)) hn
        exact (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans
          (Nat.prod_primeFactors_dvd n.natAbs)
    rw [ite_eq_left hd]
    exact prod_eq_one (fun p hp => ite_eq_left (hall p hp))
  · obtain ⟨p, hp, hpn⟩ : ∃ p ∈ s, ¬ (p : ℤ) ∣ n := by
      by_contra e
      exact hall fun p hp => by_contra fun h => e ⟨p,hp,h⟩
    have hd : ¬ ((∏ p ∈ s, p : ℕ) : ℤ) ∣ n := fun e => hpn
      (Int.natCast_dvd.mpr ((dvd_prod_of_mem (fun p : ℕ => p) hp).trans (Int.natCast_dvd.mp e)))
    rw [ite_eq_right hd]
    exact prod_eq_zero hp (ite_eq_right hpn)

theorem indicator {b : ℕ} (hb : Squarefree b) (n : ℤ) :
    (∏ r ∈ b.primeFactors, if (r : ℤ) ∣ n then (1 : ℝ) else 0) =
      if (b : ℤ) ∣ n then 1 else 0 := by
  rw [primeProductIndicator _ (fun _ h => Nat.prime_of_mem_primeFactors h),
      Nat.prod_primeFactors_of_squarefree hb]

theorem maskSplit (q : ℕ) (x y z : ℤ) :
    mask q x y z = (if (q : ℤ) ∣ x then (1 : ℝ) else 0) *
      (if (q : ℤ) ∣ y then 1 else 0) * (if (q : ℤ) ∣ z then 1 else 0) := by
  simp only [mask]
  split_ifs <;> simp_all

theorem maskProduct (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (x y z : ℤ) :
    (∏ p ∈ s, mask p x y z) = mask (∏ p ∈ s, p) x y z := by
  simp only [maskSplit, prod_mul_distrib, primeProductIndicator s hs]

theorem divisorExpansion {b : ℕ} (hb : Squarefree b) (x y z : ℤ) :
    (∏ r ∈ b.primeFactors, (1 + (r : ℝ)^2 * mask r x y z)) =
      ∑ q ∈ b.divisors, (q : ℝ)^2 * mask q x y z := by
  rw [prod_one_add]
  refine sum_bij' (fun s _ => ∏ r ∈ s, r) (fun q _ => q.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd b), hb.ne_zero⟩
  · intro q hq
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hq) hb.ne_zero)
  · intro s hs
    exact Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)
  · intro q hq
    exact Nat.prod_primeFactors_of_squarefree (hb.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq))
  · intro s hs
    have hpr : ∀ p ∈ s, p.Prime :=
      fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)
    rw [prod_mul_distrib, prod_pow, maskProduct s hpr, Nat.cast_prod]

theorem expansion {b : ℕ} (hb : Squarefree b) (x y z : ℤ) :
    (∏ r ∈ b.primeFactors, (10 * (r : ℝ) * mask r x y z + 10 / (r : ℝ))) =
      (10^b.primeFactors.card / (b : ℝ)) *
        ∑ q ∈ b.divisors, (q : ℝ)^2 * mask q x y z := by
  have hnormal : (∏ r ∈ b.primeFactors, 10 / (r : ℝ)) = 10^b.primeFactors.card / (b : ℝ) := by
    rw [prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hb]
  rw [← hnormal, ← divisorExpansion hb, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro p hp
  have h : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  field_simp
  ring

/-- The power loss is bounded by the fourth power of the divisor count. -/
theorem tenBound {b : ℕ} (hb : Squarefree b) :
    (10 : ℝ)^b.primeFactors.card ≤ (b.divisors.card : ℝ)^4 := by
  have hcard : 2^b.primeFactors.card ≤ b.divisors.card := by
    rw [← card_powerset]
    apply card_le_card_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p)
    · intro s hs
      exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd b), hb.ne_zero⟩
    · intro s hs t ht h
      have hs' : ∀ p ∈ s, p.Prime :=
        fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
      have ht' : ∀ p ∈ t, p.Prime :=
        fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
      exact (Nat.primeFactors_prod hs').symm.trans
        ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod ht'))
  have hn : (10 : ℕ)^b.primeFactors.card ≤ b.divisors.card^4 := by
    calc
      _ ≤ (2^4 : ℕ)^b.primeFactors.card := Nat.pow_le_pow_left (by decide) _
      _ = (2^b.primeFactors.card)^4 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hcard _
  exact_mod_cast hn

end Quartic.Expansion
end
end


/- File Flags.lean -/
section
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
end


/- File Split.lean -/
section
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
end


/- File Gram.lean -/
section
/-! Finite sums of positive rank-one kernels. The two-sided bound is stable
under entrywise products and controls cross sums on two translated boxes. -/
set_option autoImplicit false
open Finset
namespace Quartic.Kernel
abbrev K (α : Type*) := α → α → ℝ
variable {α ι : Type*}

inductive Gram : K α → Prop where
  | atom (f : α → ℝ) : Gram (fun x y => f x * f y)
  | add {A B : K α} : Gram A → Gram B → Gram (A + B)
  | scale {A : K α} (c : ℝ) : 0 ≤ c → Gram A → Gram (fun x y => c * A x y)

theorem unitGram : Gram (1 : K α) := by
  simpa [show (1 : K α) = (fun _ _ => (1 : ℝ)) from rfl] using
    Gram.atom (fun _ : α => (1:ℝ))

theorem Gram.sum (s : Finset ι) (F : ι → K α) (h : ∀ i ∈ s, Gram (F i)) :
    Gram (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    simpa [show (0 : K α) = (fun _ _ => (0:ℝ)) from rfl] using
      Gram.atom (fun _ : α => (0:ℝ))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Gram.atom_mul (f : α → ℝ) {B : K α} (h : Gram B) :
    Gram ((fun x y => f x * f y) * B : K α) := by
  induction h with
  | atom g =>
    convert Gram.atom (fun x => f x * g x) using 1
    funext x y
    simp only [Pi.mul_apply]
    ring
  | add _ _ ha hb => rw [mul_add]; exact .add ha hb
  | @scale A c hc _ ih =>
    convert Gram.scale c hc ih using 1
    funext x y
    simp only [Pi.mul_apply]
    ring

theorem Gram.mul {A B : K α} (h : Gram A) (k : Gram B) : Gram (A * B) := by
  induction h with
  | atom f => exact Gram.atom_mul f k
  | add _ _ ha hb => rw [add_mul]; exact .add ha hb
  | @scale A c hc _ ih =>
    convert Gram.scale c hc ih using 1
    funext x y
    simp only [Pi.mul_apply]
    ring

structure Dominates (B A : K α) : Prop where
  plus : Gram (B+A)
  minus : Gram (B-A)

theorem Dominates.mul {B A D C : K α} (h : Dominates B A) (k : Dominates D C) :
    Dominates (B*D) (A*C) := by
  constructor
  · convert Gram.scale (1/2) (by norm_num)
      ((h.plus.mul k.plus).add (h.minus.mul k.minus)) using 1
    funext x y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · convert Gram.scale (1/2) (by norm_num)
      ((h.plus.mul k.minus).add (h.minus.mul k.plus)) using 1
    funext x y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring

theorem Dominates.prod (s : Finset ι) (B A : ι → K α)
    (h : ∀ i ∈ s, Dominates (B i) (A i)) :
    Dominates (∏ i ∈ s, B i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    constructor
    · exact .add unitGram unitGram
    rw [sub_self]
    simpa [show (0 : K α) = (fun _ _ => (0:ℝ)) from rfl] using
      Gram.atom (fun _ : α => (0:ℝ))
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def bil (s : Finset ι) (A : K α) (f g : ι → α) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, A (f i) (g j)

theorem bil_add (s : Finset ι) (A B : K α) (f g : ι → α) :
    bil s (A+B) f g = bil s A f g + bil s B f g := by
  simp only [bil, Pi.add_apply, sum_add_distrib]

theorem bil_sub (s : Finset ι) (A B : K α) (f g : ι → α) :
    bil s (A-B) f g = bil s A f g - bil s B f g := by
  simp only [bil, Pi.sub_apply, sum_sub_distrib]

theorem bil_scale (s : Finset ι) (A : K α) (f g : ι → α) (c : ℝ) :
    bil s (fun x y => c * A x y) f g = c * bil s A f g := by
  simp only [bil, Finset.mul_sum]

theorem Gram.compare {A : K α} (h : Gram A) (s : Finset ι) (f g : ι → α) (t : ℝ) :
    2*t*bil s A f g ≤ bil s A f f + t^2*bil s A g g := by
  induction h with
  | atom a =>
    simp only [bil, ← Finset.mul_sum, ← Finset.sum_mul]
    nlinarith [sq_nonneg ((∑ i ∈ s, a (f i)) - t*(∑ j ∈ s, a (g j)))]
  | add _ _ ha hb =>
    simp only [bil_add]
    linarith
  | @scale A c hc _ ih =>
    simp only [bil_scale]
    linarith [mul_le_mul_of_nonneg_left ih hc]

theorem Dominates.translate {B A : K α} (h : Dominates B A)
    (s : Finset ι) (f g : ι → α) (ht : bil s B f f = bil s B g g) :
    bil s A f g ≤ bil s B g g := by
  have i := h.plus.compare s f g 1
  have j := h.minus.compare s f g (-1)
  simp only [bil_add, bil_sub] at i j
  linarith

end Quartic.Kernel
end


/- File Triangle.lean -/
section
/-! Interval differences for the triangular majorant in a translated box.
All counts are ordered. The two projections used below keep the end points
of the interval explicit and work for the empty interval too. -/
set_option autoImplicit false
open Finset
namespace Quartic.Triangle

def congruent (L q : ℕ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter fun p => p.1 % q = p.2 % q

def differences (L : ℕ) (n : ℤ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter fun p => (p.1 : ℤ) - p.2 = n

/-- On congruent pairs, x and the quotient of y by q recover y. -/
theorem congruent_card_le (L q : ℕ) :
    (congruent L q).card ≤ L * (L / q + 1) := by
  have bound : (congruent L q).card ≤ (range L ×ˢ range (L / q + 1)).card := by
    apply card_le_card_of_injOn (fun p => (p.1, p.2 / q))
    · intro p hp
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨hx, mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hy))))⟩
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hr he
      obtain ⟨hxu, hq⟩ : x = u ∧ y / q = v / q := Prod.mk.inj he
      have hm : y % q = v % q := by
        calc
          y % q = x % q := (mem_filter.mp hp).2.symm
          _ = u % q := by rw [hxu]
          _ = v % q := (mem_filter.mp hr).2
      refine Prod.ext hxu ?_
      change y = v
      calc
        y = y % q + q * (y / q) := (Nat.mod_add_div y q).symm
        _ = v % q + q * (v / q) := by rw [hm, hq]
        _ = v := Nat.mod_add_div v q
  simpa only [card_product, card_range] using bound

/-- Exact triangular multiplicity, including negative differences and both tails. -/
theorem difference_card (L : ℕ) (n : ℤ) :
    (differences L n).card = L - n.natAbs := by
  suffices h : (differences L n).card = (range (L - n.natAbs)).card by
    simpa only [card_range] using h
  apply Nat.le_antisymm
  · apply card_le_card_of_injOn (fun p => min p.1 p.2)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hxy, he⟩ := mem_filter.mp hp
      have hx : x < L := mem_range.mp (mem_product.mp hxy).1
      have hy : y < L := mem_range.mp (mem_product.mp hxy).2
      change (x : ℤ) - y = n at he
      apply mem_range.mpr
      change min x y < L - n.natAbs
      omega
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hr he
      have hp' : (x : ℤ) - y = n := (mem_filter.mp hp).2
      have hr' : (u : ℤ) - v = n := (mem_filter.mp hr).2
      change min x y = min u v at he
      exact Prod.ext (show x = u by omega) (show y = v by omega)
  · apply card_le_card_of_injOn (fun k => (k + n.toNat, k + (-n).toNat))
    · intro k hk
      have hk' := mem_range.mp hk
      apply mem_filter.mpr
      change (k + n.toNat, k + (-n).toNat) ∈ range L ×ˢ range L ∧
        ((k + n.toNat : ℕ) : ℤ) - ((k + (-n).toNat : ℕ) : ℤ) = n
      exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega⟩
    · intro k _ j _ he
      exact Nat.add_right_cancel (Prod.mk.inj he).1

theorem triangle_lower (L : ℕ) (n : ℤ) (hn : 2 * n.natAbs ≤ L) :
    L ≤ 2 * (differences L n).card := by
  rw [difference_card]
  omega

/-- The bound also applies to a box centred at any integer c. -/
theorem translated_lower (L : ℕ) (c z : ℤ) (hz : 2 * (z - c).natAbs ≤ L) :
    L ≤ 2 * ((range L ×ˢ range L).filter fun p =>
      c + ((p.1 : ℤ) - p.2) = z).card := by
  have hs : ((range L ×ˢ range L).filter fun p =>
      c + ((p.1 : ℤ) - p.2) = z) = differences L (z - c) := by
    apply filter_congr
    intro p _
    omega
  rw [hs]
  exact triangle_lower L (z - c) hz

/-- The predicate selected by summing characters of order dividing q. -/
theorem dvd_filter (L q : ℕ) :
    ((range L ×ˢ range L).filter fun p =>
      (q : ℤ) ∣ (p.1 : ℤ) - p.2) = congruent L q := by
  apply filter_congr
  intro p _
  rw [← Nat.modEq_iff_dvd]
  exact eq_comm

/-- The estimate with all denominators cleared, for direct use after orthogonality. -/
theorem dvd_card_bound (L q : ℕ) :
    q * ((range L ×ˢ range L).filter fun p =>
      (q : ℤ) ∣ (p.1 : ℤ) - p.2).card ≤ L * (L + q) := by
  rw [dvd_filter]
  refine (Nat.mul_le_mul_left q (congruent_card_le L q)).trans ?_
  rw [Nat.mul_left_comm q L, Nat.mul_add, Nat.mul_one]
  exact Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.mul_div_le L q) q)

end Quartic.Triangle
end


/- File LatticeBase.lean -/
section
/-! An integral split basis of the kernel of a primitive linear form on ℤ⁴.
The two matrices are integral, and their product in the ambient space
removes precisely the component along the chosen Bézout vector. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Quartic.LatticeBase

abbrev Vec4 := Fin 4 → ℤ
abbrev Vec3 := Fin 3 → ℤ

/-- Projection along u onto the integral kernel. It uses no division. -/
noncomputable def proj (f : Vec4 →ₗ[ℤ] ℤ) (u : Vec4) (hu : f u = 1) :
    Vec4 →ₗ[ℤ] LinearMap.ker f :=
  LinearMap.codRestrict _ (LinearMap.id - f.smulRight u) fun z => by
    rw [LinearMap.mem_ker]
    change f (z - f z • u) = 0
    rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]

theorem proj_apply (f : Vec4 →ₗ[ℤ] ℤ) (u : Vec4) (hu : f u = 1) (z : Vec4) :
    (proj f u hu z : Vec4) = z - f z • u := rfl

/-- The primitive form splits off one copy of ℤ, so its integral kernel
is free of rank three. Freeness is the standard PID result. -/
theorem rank_three (f : Vec4 →ₗ[ℤ] ℤ) (u : Vec4) (hu : f u = 1) :
    Module.finrank ℤ (LinearMap.ker f) = 3 := by
  let π := proj f u hu
  have hs : Function.Bijective (π.prod f) := by
    constructor
    · intro x y h
      have h₁ : π x = π y := congrArg Prod.fst h
      have h₂ : f x = f y := congrArg Prod.snd h
      have h₃ := congrArg (fun v : LinearMap.ker f => (v : Vec4)) h₁
      change x - f x • u = y - f y • u at h₃
      rw [h₂] at h₃
      rw [← sub_add_cancel x (f y • u), h₃, sub_add_cancel]
    · rintro ⟨v,t⟩
      have hv : f (v : Vec4) = 0 := LinearMap.mem_ker.mp v.property
      have hft : f ((v : Vec4) + t • u) = t := by
        rw [map_add, map_smul, hv, hu, smul_eq_mul, mul_one, zero_add]
      refine ⟨(v : Vec4) + t • u, Prod.ext (Subtype.ext ?_) hft⟩
      change (v : Vec4) + t • u - f ((v : Vec4) + t • u) • u = (v : Vec4)
      rw [hft, add_sub_cancel_right]
  have h := (LinearEquiv.ofBijective (π.prod f) hs).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
  omega

/-- A pair of inverse coordinate maps on the kernel, extended to the
ambient module by projecting along u. -/
theorem split_maps (f : Vec4 →ₗ[ℤ] ℤ) (u : Vec4) (hu : f u = 1) :
    ∃ (b : Vec3 →ₗ[ℤ] Vec4) (n : Vec4 →ₗ[ℤ] Vec3),
      (∀ x, f (b x) = 0) ∧ (∀ x, n (b x) = x) ∧
      (∀ z, b (n z) = z - f z • u) ∧ n u = 0 := by
  let e : Vec3 ≃ₗ[ℤ] LinearMap.ker f :=
    LinearEquiv.ofFinrankEq _ _ (by rw [rank_three f u hu, Module.finrank_pi, Fintype.card_fin])
  let b := (LinearMap.ker f).subtype.comp e.toLinearMap
  let n := e.symm.toLinearMap.comp (proj f u hu)
  have hb (x : Vec3) : f (b x) = 0 := LinearMap.mem_ker.mp (e x).property
  refine ⟨b, n, hb, ?_, ?_, ?_⟩
  · intro x
    have h : proj f u hu (b x) = e x := by
      apply Subtype.ext
      rw [proj_apply, hb, zero_smul, sub_zero]
      rfl
    change e.symm (proj f u hu (b x)) = x
    rw [h, LinearEquiv.symm_apply_apply]
  · intro z
    change (e (e.symm (proj f u hu z)) : Vec4) = _
    rw [LinearEquiv.apply_symm_apply, proj_apply]
  · have h : proj f u hu u = 0 := by
      apply Subtype.ext
      rw [proj_apply, hu, one_smul, sub_self]
      rfl
    change e.symm (proj f u hu u) = 0
    rw [h, map_zero]

/-- The columns of B form an integral basis of the lattice. The matrix N
recovers coordinates and kills the chosen complementary primitive direction. -/
theorem exists_basis (h : Fin 4 → ℤ)
    (primitive : ∃ u : Fin 4 → ℤ, ∑ i, h i * u i = 1) :
    ∃ (B : Matrix (Fin 4) (Fin 3) ℤ) (N : Matrix (Fin 3) (Fin 4) ℤ) (u : Fin 4 → ℤ),
      (∑ i, h i * u i = 1) ∧ (∀ j, ∑ i, h i * B i j = 0) ∧ N * B = 1 ∧
      (∀ z : Fin 4 → ℤ, (∑ i, h i * z i) = 0 → B.mulVec (N.mulVec z) = z) ∧
      (∀ z : Fin 4 → ℤ, B.mulVec (N.mulVec z) + (∑ i, h i * z i) • u = z) ∧
      N.mulVec u = 0 := by
  obtain ⟨u, hu⟩ := primitive
  let f : Vec4 →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ h
  obtain ⟨b, n, hb, hnb, hbn, hnu⟩ := split_maps f u hu
  refine ⟨LinearMap.toMatrix' b, LinearMap.toMatrix' n, u, hu, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hb (Pi.single j 1)
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext hnb)
  · intro z hz
    change f z = 0 at hz
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hbn, hz, zero_smul, sub_zero]
  · intro z
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hbn]
    exact sub_add_cancel _ (f z • u)
  · rw [LinearMap.toMatrix'_mulVec, hnu]

end Quartic.LatticeBase
end


/- File LatticeWidth.lean -/
section
/-! Width of the coordinate intervals for an integral rank-three basis.
The Gram estimate is proved by an explicit sum of squares, including
singular replacement matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Finset
namespace Quartic.LatticeWidth

abbrev BasisMatrix := Matrix (Fin 4) (Fin 3) ℤ

def lenSq (B : BasisMatrix) (j : Fin 3) := ∑ i, (B i j)^2

/-- Gram determinant bound with no assumption on rank. -/
theorem gram (B : BasisMatrix) : (Bᵀ * B).det ≤ ∏ j, lenSq B j := by
  let G := Bᵀ * B
  have pair (j k : Fin 3) : G j k = ∑ i, B i j * B i k := by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
  have sym (j k : Fin 3) : G j k = G k j := by
    rw [pair, pair]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have diag (j : Fin 3) : lenSq B j = G j j := by
    simp only [lenSq, pair, sq]
  have hp : 0 ≤ G 2 2 := by
    rw [← diag]
    exact sum_nonneg fun i _ => sq_nonneg _
  have hs : 0 ≤ G 0 0 * (G 1 2)^2 - 2 * G 0 1 * G 1 2 * G 0 2 +
      G 1 1 * (G 0 2)^2 := by
    calc
      0 ≤ ∑ i, (B i 0 * G 1 2 - B i 1 * G 0 2)^2 :=
        sum_nonneg fun i _ => sq_nonneg _
      _ = _ := by
        rw [pair 0 0, pair 0 1, pair 1 1]
        simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
  change G.det ≤ _
  rw [det_fin_three, sym 2 1, sym 1 0, sym 2 0, Fin.prod_univ_three, diag, diag, diag]
  apply sub_nonneg.mp
  calc
    0 ≤ (G 0 0 * (G 1 2)^2 - 2 * G 0 1 * G 1 2 * G 0 2 +
        G 1 1 * (G 0 2)^2) + G 2 2 * (G 0 1)^2 :=
      add_nonneg hs (mul_nonneg hp (sq_nonneg _))
    _ = _ := by ring

/-- Replacing column j by Bx multiplies the Gram determinant by x_j². -/
theorem replacement (B : BasisMatrix) (x : Fin 3 → ℤ) (j : Fin 3) :
    ((B.updateCol j (B.mulVec x))ᵀ * (B.updateCol j (B.mulVec x))).det =
      (x j)^2 * (Bᵀ * B).det := by
  let M := (1 : Matrix (Fin 3) (Fin 3) ℤ).updateCol j x
  have hM : M.det = x j := by
    simpa [M, Matrix.one_apply] using
      (Matrix.det_updateCol_sum (1 : Matrix (Fin 3) (Fin 3) ℤ) j x)
  have hu : B.updateCol j (B.mulVec x) = B * M := by
    rw [show M = _ from rfl, Matrix.mul_updateCol, Matrix.mul_one]
  rw [hu, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B M,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM]
  ring

/-- The product of column lengths squared changes only in column j.
Multiplying through avoids division even if one of the columns vanishes. -/
theorem replacementProduct (B : BasisMatrix) (z : Fin 4 → ℤ) (j : Fin 3) :
    (∏ k, lenSq (B.updateCol j z) k) * lenSq B j =
      (∑ i, (z i)^2) * ∏ k, lenSq B k := by
  have he : ∏ k ∈ univ.erase j, lenSq (B.updateCol j z) k =
      ∏ k ∈ univ.erase j, lenSq B k := by
    refine prod_congr rfl fun k hk => ?_
    simp only [lenSq, Matrix.updateCol_ne (mem_erase.mp hk).1]
  have hj : lenSq (B.updateCol j z) j = ∑ i, (z i)^2 := by
    simp only [lenSq, Matrix.updateCol_self]
  rw [← mul_prod_erase univ (lenSq (B.updateCol j z)) (mem_univ j),
      ← mul_prod_erase univ (lenSq B) (mem_univ j), he, hj]
  ring

theorem bound (B : Matrix (Fin 4) (Fin 3) ℤ) (hd : 0 < (Bᵀ*B).det)
    (hprod : (∏ j, ∑ i, (B i j)^2) ≤ 8 * (Bᵀ*B).det)
    (x : Fin 3 → ℤ) (j : Fin 3) :
    (x j)^2 * (∑ i, (B i j)^2) ≤ 8 * (∑ i, (B.mulVec x i)^2) := by
  have hj : 0 ≤ lenSq B j := sum_nonneg fun _ _ => sq_nonneg _
  have hz : 0 ≤ ∑ i, (B.mulVec x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  change (x j)^2 * lenSq B j ≤ _
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = ((B.updateCol j (B.mulVec x))ᵀ * (B.updateCol j (B.mulVec x))).det *
        lenSq B j := by rw [replacement]; ring
    _ ≤ (∏ k, lenSq (B.updateCol j (B.mulVec x)) k) * lenSq B j :=
      mul_le_mul_of_nonneg_right (gram _) hj
    _ = (∑ i, (B.mulVec x i)^2) * ∏ k, lenSq B k := replacementProduct _ _ _
    _ ≤ (∑ i, (B.mulVec x i)^2) * (8 * (Bᵀ*B).det) :=
      mul_le_mul_of_nonneg_left hprod hz
    _ = _ := by ring

end Quartic.LatticeWidth
end


/- File LatticeSize.lean -/
section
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
end


/- File LatticeDet.lean -/
section
/-! Gram determinant of a primitive integral hyperplane basis. -/

set_option autoImplicit false
open scoped Matrix

namespace Quartic.LatticeDet

/-- The squared covolume of the integer basis B is the squared length of h.
The only identities needed are h·u = 1, hᵀB = 0 and NB = 1. -/
theorem gram_det (h : Fin 4 → ℤ) (B : Matrix (Fin 4) (Fin 3) ℤ)
    (N : Matrix (Fin 3) (Fin 4) ℤ) (u : Fin 4 → ℤ)
    (hu : ∑ i, h i * u i = 1) (hb : ∀ j, ∑ i, h i * B i j = 0)
    (hn : N * B = 1) : (Bᵀ * B).det = ∑ i, (h i) ^ 2 := by
  let rows (D : Matrix (Fin 3) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of (Fin.cons h (fun j => D j))
  let cols (x : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
    (Matrix.of (Fin.cons x (fun j => Bᵀ j)))ᵀ
  -- The first row of the product is (h·x, 0, 0, 0). Its complementary
  -- minor is DB, so a first-row expansion works for any D and x.
  have product (D : Matrix (Fin 3) (Fin 4) ℤ) (x : Fin 4 → ℤ) :
      (rows D).det * (cols x).det = (∑ i, h i * x i) * (D * B).det := by
    let A := rows D * cols x
    have h₀ : A 0 0 = ∑ i, h i * x i := by
      simp only [A, Matrix.mul_apply, rows, cols, Matrix.transpose_apply, Matrix.of_apply,
        Fin.cons_zero]
    have hz (j : Fin 3) : A 0 j.succ = 0 := by
      simpa only [A, Matrix.mul_apply, rows, cols, Matrix.transpose_apply, Matrix.of_apply,
        Fin.cons_zero, Fin.cons_succ] using hb j
    have hm : A.submatrix Fin.succ Fin.succ = D * B := by
      ext i j
      simp only [A, Matrix.submatrix_apply, Matrix.mul_apply, rows, cols,
        Matrix.transpose_apply, Matrix.of_apply, Fin.cons_succ]
    rw [← Matrix.det_mul]
    change A.det = _
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, h₀, Fin.succAbove_zero, hm, hz,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  -- The two completion determinants are integer units with product one.
  have units := product N u
  rw [hu, hn, Matrix.det_one, mul_one] at units
  have same := Int.eq_of_mul_eq_one units
  have gram := product Bᵀ u
  have ht : rows Bᵀ = (cols h)ᵀ := rfl
  rw [ht, Matrix.det_transpose, hu, one_mul] at gram
  have norm := product N h
  rw [hn, Matrix.det_one, mul_one] at norm
  rw [← gram, ← same, mul_comm, norm]
  simp only [sq]

end Quartic.LatticeDet
end


/- File LatticeGram.lean -/
section
/-! Integral Gram matrices for three columns, and the integral potential
used to select a basis. All determinants and dot products are over ℤ. -/
set_option autoImplicit false
open Matrix Finset
namespace Quartic.LatticeReduce

abbrev Frame := Matrix (Fin 4) (Fin 3) ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def gram (B : Frame) : Mat := Bᵀ * B
def area (M : Mat) : ℤ := M 0 0 * M 1 1 - M 0 1 ^ 2
def cross (M : Mat) : ℤ := M 0 0 * M 1 2 - M 0 1 * M 0 2
def cost (M : Mat) : ℤ := M 0 0 * area M

theorem gram_symm (B : Frame) (i j : Fin 3) : gram B i j = gram B j i := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem gram_diag (B : Frame) (j : Fin 3) :
    gram B j j = ∑ i, (B i j)^2 := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem gram_mul (B : Frame) (U : Mat) : gram (B * U) = Uᵀ * gram B * U := by
  simp only [gram, Matrix.transpose_mul, Matrix.mul_assoc]

theorem gram_det (B : Frame) (U : Mat) (h : IsUnit U.det) :
    (gram (B * U)).det = (gram B).det := by
  rw [gram_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases Int.isUnit_iff.mp h with e | e <;> rw [e] <;> ring

theorem det_identity (B : Frame) :
    gram B 0 0 * (gram B).det =
    area (gram B) * (gram B 0 0 * gram B 2 2 - gram B 0 2 ^ 2) - cross (gram B)^2 := by
  rw [Matrix.det_fin_three, gram_symm B 2 1, gram_symm B 1 0, gram_symm B 2 0]
  unfold area cross
  ring

theorem area_nonneg (B : Frame) : 0 ≤ area (gram B) := by
  unfold area
  rw [gram_diag, gram_diag]
  exact sub_nonneg.mpr (sum_mul_sq_le_sq_mul_sq univ (fun i => B i 0) (fun i => B i 1))

theorem diag_nonneg (B : Frame) (j : Fin 3) : 0 ≤ gram B j j := by
  rw [gram_diag]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem diag_pos (B : Frame) (h : 0 < (gram B).det) (j : Fin 3) :
    0 < gram B j j := by
  refine lt_of_le_of_ne (diag_nonneg B j) ?_
  intro e
  rw [gram_diag] at e
  have hv : ∀ i, B i j = 0 := by
    intro i
    have h0 := (sum_eq_zero_iff_of_nonneg (f := fun k => (B k j)^2)
      (fun _ _ => sq_nonneg _)).mp e.symm i (mem_univ i)
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h0
  exact h.ne' (Matrix.det_eq_zero_of_row_eq_zero j (fun k => by
    simp [gram, Matrix.mul_apply, hv]))

theorem area_pos (B : Frame) (h : 0 < (gram B).det) : 0 < area (gram B) := by
  refine lt_of_le_of_ne (area_nonneg B) ?_
  intro e
  have ht := mul_pos (diag_pos B h 0) h
  rw [det_identity, ← e, zero_mul] at ht
  exact (not_lt_of_ge (sub_nonpos.mpr (sq_nonneg _))) ht

def minimal (B : Frame) : Prop :=
  ∀ U : Mat, IsUnit U.det → cost (gram B) ≤ cost (gram (B*U))

/-- Minimizing over integer unimodular changes is legitimate because the
potential is nonnegative and integer valued. -/
theorem choose_min (B : Frame) : ∃ U : Mat, IsUnit U.det ∧ minimal (B*U) := by
  let P := fun z : ℤ => ∃ U : Mat, IsUnit U.det ∧ cost (gram (B*U)) = z
  have h0 : ∃ b : ℤ, ∀ z, P z → b ≤ z := by
    refine ⟨0, ?_⟩
    rintro _ ⟨U, _, rfl⟩
    exact mul_nonneg (diag_nonneg _ 0) (area_nonneg _)
  have h1 : ∃ z, P z := ⟨_, 1, by simp, rfl⟩
  obtain ⟨_, ⟨U, hu, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := P) h0 h1
  refine ⟨U, hu, ?_⟩
  intro W hw
  apply hmin
  exact ⟨U*W, by rw [Matrix.det_mul]; exact hu.mul hw, by rw [Matrix.mul_assoc]⟩

theorem stay_min (B : Frame) (U : Mat) (hu : IsUnit U.det)
    (hm : minimal B) (he : cost (gram (B*U)) = cost (gram B)) : minimal (B*U) := by
  intro V hv
  rw [he, Matrix.mul_assoc]
  exact hm (U*V) (by rw [Matrix.det_mul]; exact hu.mul hv)

/-- Ties at half the modulus may be resolved on either side. -/
theorem choose_integer (m w : ℤ) (hm : 0 < m) : ∃ k : ℤ, |2 * (w + m*k)| ≤ m := by
  have h := Int.emod_add_mul_ediv w m
  have h0 := Int.emod_nonneg w hm.ne'
  have h1 := Int.emod_lt_of_pos w hm
  by_cases h2 : 2*(w%m) ≤ m
  · refine ⟨-(w/m), ?_⟩
    rw [mul_neg, abs_le]
    omega
  · refine ⟨-(w/m)-1, ?_⟩
    rw [mul_sub, mul_neg, mul_one, abs_le]
    omega

end Quartic.LatticeReduce
end


/- File LatticeScalar.lean -/
section
/-! A scalar estimate for reduced integral Gram data in rank three. -/
set_option autoImplicit false

namespace Quartic.LatticeReduce

private lemma four_sq {x y : ℤ} (h : |2*x| ≤ y) : 4*x^2 ≤ y^2 := by
  rcases abs_le.mp h with ⟨hl, hu⟩
  have hp := mul_nonneg (show 0 ≤ y + 2*x by omega) (show 0 ≤ y - 2*x by omega)
  linarith only [hp]

/-- The product of the three diagonal entries is at most eight times
the determinant under the displayed size and minimum conditions. -/
theorem scalar (a b c d e f D : ℤ) (ha : 0 < a) (hA : 0 < a*b-d^2)
    (hd : 0 < D) (hdet : a*D = (a*b-d^2)*(a*c-e^2) - (a*f-d*e)^2)
    (hab : a ≤ b) (hAC : a*b-d^2 ≤ a*c-e^2)
    (hd' : |2*d| ≤ a) (he : |2*e| ≤ a) (hf : |2*(a*f-d*e)| ≤ a*b-d^2) :
    a*b*c ≤ 8*D := by
  have hab' := mul_le_mul_of_nonneg_left hab ha.le
  have h₁ : a*b ≤ 2*(a*b-d^2) := by
    linarith only [hab', four_sq hd', sq_nonneg d]
  have h₂ : a*c ≤ 2*(a*c-e^2) := by
    linarith only [hab', h₁, hAC, four_sq he, sq_nonneg e]
  have hac : 0 ≤ a*c := by linarith only [hA, hAC, sq_nonneg e]
  have hprod := mul_le_mul h₁ h₂ hac (show 0 ≤ 2*(a*b-d^2) by omega)
  have hs := mul_le_mul_of_nonneg_left hAC hA.le
  have h₃ : 3*((a*b-d^2)*(a*c-e^2)) ≤ 4*(a*D) := by
    linarith only [four_sq hf, hs, hdet]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hprod, h₃, mul_pos ha hd]

end Quartic.LatticeReduce
end


/- File Secant.lean -/
section
/-! A rational point off the plane cubic supplies the direction at infinity
on a projective line. Dehomogenizing gives a polynomial of degree at most
three with explicitly nonzero cubic coefficient. -/
set_option autoImplicit false
open Polynomial Finset
namespace Quartic.Secant
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def cubic (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x : V) : F :=
  ∑ i, a i * (B x i)^3

theorem cubic_smul (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x : V) (r : F) :
    cubic a B (r • x) = r^3 * cubic a B x := by
  simp only [cubic, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

noncomputable def poly (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x y : V) : F[X] :=
  ∑ i, C (a i) * (C (B x i) * X + C (B y i)) ^ 3

theorem poly_eval (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x y : V) (t : F) :
    (poly a B x y).eval t = cubic a B (y + t • x) := by
  simp only [poly, cubic, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_C, eval_X,
    map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem linear_degree (r s : F) : (C r * X + C s).natDegree ≤ 1 := by
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · rw [natDegree_C]
    exact Nat.zero_le _

theorem poly_degree (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x y : V) :
    (poly a B x y).natDegree ≤ 3 := by
  unfold poly
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 3 (linear_degree _ _))

theorem poly_lead (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x y : V) :
    (poly a B x y).coeff 3 = cubic a B x := by
  unfold poly cubic
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul]
  have hc : ((C (B x i) * X + C (B y i))^3).coeff 3 =
      (C (B x i) * X + C (B y i)).coeff 1 ^ 3 :=
    coeff_pow_of_natDegree_le (m := 3) (linear_degree _ _)
  rw [hc]
  simp

/-- Extend x to a basis of the two-dimensional vector kernel. -/
theorem second [FiniteDimensional F V] (dim : Module.finrank F V = 3)
    (l : Module.Dual F V) (hl : l ≠ 0) (x : V) (hx : l x = 0) (hn : x ≠ 0) :
    ∃ y : V, l y = 0 ∧ ∀ z : V, l z = 0 → ∃ u v : F, u • x + v • y = z := by
  let W := LinearMap.ker l
  let x' : W := ⟨x, LinearMap.mem_ker.mpr hx⟩
  have hx' : x' ≠ 0 := fun e => hn (congrArg Subtype.val e)
  have hd : Module.finrank F W = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    unfold W
    omega
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := F)
    (show 1 < Module.finrank F W by omega) hx'
  have hsp := hy.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hd])
  have hr : Set.range ![x',y] = ({x',y} : Set W) := by ext w; simp [Matrix.range_cons, or_comm]
  rw [hr] at hsp
  refine ⟨y.val, LinearMap.mem_ker.mp y.property, ?_⟩
  intro z hz
  let z' : W := ⟨z, LinearMap.mem_ker.mpr hz⟩
  have hz' : z' ∈ Submodule.span F ({x',y} : Set W) := by rw [hsp]; exact Submodule.mem_top
  obtain ⟨u,v,he⟩ := Submodule.mem_span_pair.mp hz'
  exact ⟨u,v,congrArg Subtype.val he⟩

/-- Intersection bound for a line admitting a rational point off the cubic. -/
theorem degree [Fintype F] [DecidableEq F] [FiniteDimensional F V]
    [Fintype (Projectivization F V)] (dim : Module.finrank F V = 3)
    (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (l : Module.Dual F V) (hl : l ≠ 0)
    (off : ∃ x, l x = 0 ∧ cubic a B x ≠ 0) :
    ((Finset.univ : Finset (Projectivization F V)).filter
      (fun p => cubic a B p.rep = 0 ∧ l p.rep = 0)).card ≤ 3 := by
  classical
  obtain ⟨x,hx,hcx⟩ := off
  have hxn : x ≠ 0 := by
    intro e
    exact hcx (by simp [e, cubic])
  obtain ⟨y,_,hspan⟩ := second dim l hl x hx hxn
  let P := poly a B x y
  have hP : P ≠ 0 := by
    intro he
    apply hcx
    rw [← poly_lead a B x y]
    change P.coeff 3 = 0
    rw [he, coeff_zero]
  let point : F → Projectivization F V := fun t =>
    if h : y + t • x ≠ 0 then Projectivization.mk F (y + t • x) h
    else Projectivization.mk F x hxn
  refine le_trans (b := P.roots.toFinset.card) ?_
    (P.roots.toFinset_card_le.trans ((card_roots' P).trans (poly_degree a B x y)))
  apply card_le_card_of_surjOn point
  intro p hp
  obtain ⟨hc,hz⟩ := (mem_filter.mp hp).2
  obtain ⟨u,v,he⟩ := hspan p.rep hz
  have hv : v ≠ 0 := by
    intro e
    rw [e, zero_smul, add_zero] at he
    rw [← he, cubic_smul] at hc
    have hu := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp ((mul_eq_zero.mp hc).resolve_right hcx)
    exact p.rep_ne_zero (by rw [← he, hu, zero_smul])
  let t := v⁻¹ * u
  have ht : y + t • x = v⁻¹ • p.rep := by
    rw [← he, smul_add, inv_smul_smul₀ hv, ← mul_smul, add_comm]
  have ht0 : y + t • x ≠ 0 := by
    rw [ht]
    exact smul_ne_zero (inv_ne_zero hv) p.rep_ne_zero
  refine ⟨t, ?_, ?_⟩
  · apply Multiset.mem_toFinset.mpr
    apply (mem_roots hP).mpr
    change (poly a B x y).eval t = 0
    rw [poly_eval, ht, cubic_smul, hc, mul_zero]
  · unfold point
    rw [dite_eq_left ht0]
    exact ((Projectivization.mk_eq_mk_iff' F _ _ ht0 p.rep_ne_zero).mpr
      ⟨v⁻¹, ht.symm⟩).trans p.mk_rep

end Quartic.Secant
end


/- File Pivot.lean -/
section
/-! Two coordinate functionals on the plane cut out by a nonzero linear form. -/

set_option autoImplicit false

namespace Quartic.Pivot

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- After permuting the four output coordinates, the restriction of B to
the kernel of l admits two vectors with the identity as their first two rows. -/
theorem pivot (dim : Module.finrank F V = 3) (B : V →ₗ[F] (Fin 4 → F))
    (inj : Function.Injective B) (l : Module.Dual F V) (hl : l ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin 4)) (u v : V), l u = 0 ∧ l v = 0 ∧
      B u (σ 0) = 1 ∧ B u (σ 1) = 0 ∧ B v (σ 0) = 0 ∧ B v (σ 1) = 1 := by
  have coord (x : V) (hx : x ≠ 0) : ∃ i, B x i ≠ 0 := by
    by_contra! h
    exact hx (inj (by rw [map_zero]; exact funext h))
  -- The first pivot is a coordinate that is nonzero somewhere on the plane.
  have hdim : Module.finrank F (LinearMap.ker l) = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    omega
  obtain ⟨s, hs⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank F (LinearMap.ker l) by omega)
  obtain ⟨i, hi⟩ := coord s (fun e => hs (Submodule.coe_eq_zero.mp e))
  -- Killing that coordinate inside the plane leaves a line.
  let f : Module.Dual F (LinearMap.ker l) :=
    (LinearMap.proj i).comp (B.comp (LinearMap.ker l).subtype)
  have hf : f ≠ 0 := fun e => hi (show f s = 0 by rw [e, LinearMap.zero_apply])
  have hline : 0 < Module.finrank F (LinearMap.ker f) := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    omega
  obtain ⟨t, ht⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hline
  let y : V := t.val.val
  have hy : y ≠ 0 :=
    fun e => ht (Submodule.coe_eq_zero.mp (Submodule.coe_eq_zero.mp e))
  have hyi : B y i = 0 := t.property
  obtain ⟨j, hj⟩ := coord y hy
  have hij : i ≠ j := by rintro rfl; exact hj hyi
  -- Normalize both pivots, then clear the remaining off-diagonal entry.
  let v : V := (B y j)⁻¹ • y
  let u : V := (B s i)⁻¹ • ((s : V) - B s j • v)
  have hly : l y = 0 := t.val.property
  have hls : l s = 0 := s.property
  have hlv : l v = 0 := by simp [v, hly]
  have hlu : l u = 0 := by simp [u, hls, hlv]
  have hvi : B v i = 0 := by simp [v, hyi]
  have hvj : B v j = 1 := by simp [v, hj]
  have hui : B u i = 1 := by simp [u, hvi, hi]
  have huj : B u j = 0 := by simp [u, hvj]
  -- First move 0 to i, then move the image of 1 to j while fixing i.
  let τ := Equiv.swap (0 : Fin 4) i
  let σ := τ.trans (Equiv.swap (τ 1) j)
  have hτ : τ 0 = i := Equiv.swap_apply_left _ _
  have hiτ : i ≠ τ 1 := by rw [← hτ]; exact τ.injective.ne (by decide)
  have hσ₀ : σ 0 = i := by
    change Equiv.swap (τ 1) j (τ 0) = i
    rw [hτ, Equiv.swap_apply_of_ne_of_ne hiτ hij]
  have hσ₁ : σ 1 = j := Equiv.swap_apply_left _ _
  refine ⟨σ, u, v, hlu, hlv, ?_⟩
  rw [hσ₀, hσ₁]
  exact ⟨hui, huj, hvi, hvj⟩

end Quartic.Pivot
end


/- File Pencil.lean -/
section
/-! Cardinalities of the whole dual projective plane, of the pencil at a
point, and of the pencil through two distinct projective points. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
open scoped LinearAlgebra.Projectivization
open Finset
namespace Quartic.Pencil

/-- Pull an incidence condition on representatives back to a projective
subspace, without choosing any normalized representative. -/
theorem card_of_rep_mem {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [Fintype (ℙ F W)] (U : Submodule F W) (P : ℙ F W → Prop)
    [DecidablePred P] (ok : ∀ l, P l ↔ l.rep ∈ U) :
    ((univ : Finset (ℙ F W)).filter P).card = Nat.card (ℙ F U) := by
  let f : ℙ F U → ℙ F W := Projectivization.map U.subtype U.subtype_injective
  have hf (x : ℙ F U) : P (f x) := by
    apply (ok _).mpr
    rw [← x.mk_rep]
    unfold f
    rw [Projectivization.map_mk]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
      (U.subtype x.rep) (fun h => x.rep_ne_zero (Submodule.coe_eq_zero.mp h))
    rw [← ha]
    exact U.smul_mem (a : F) x.rep.property
  let g : ℙ F U → {l : ℙ F W // P l} := fun x => ⟨f x, hf x⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact (Projectivization.map_injective U.subtype U.subtype_injective)
        (congrArg Subtype.val h)
    · rintro ⟨l,hl⟩
      let w : U := ⟨l.rep, (ok l).mp hl⟩
      have hn : w ≠ 0 := fun h => l.rep_ne_zero (Submodule.coe_eq_zero.mpr h)
      refine ⟨Projectivization.mk F w hn, Subtype.ext ?_⟩
      exact l.mk_rep
  rw [← Fintype.card_subtype P, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

theorem card_filter_dim {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [Fintype (ℙ F W)] (U : Submodule F W) (P : ℙ F W → Prop)
    [DecidablePred P] {n : ℕ} (hr : Module.finrank F U = n)
    (ok : ∀ l, P l ↔ l.rep ∈ U) :
    ((univ : Finset (ℙ F W)).filter P).card = ∑ i ∈ range n, Fintype.card F ^ i := by
  rw [card_of_rep_mem U P ok, Projectivization.card_of_finrank F U hr, Nat.card_eq_fintype_card]

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype (ℙ F (Module.Dual F V))]

/-- There are q² + q + 1 projective classes of nonzero linear forms. -/
theorem total (dim : Module.finrank F V = 3) :
    Fintype.card (ℙ F (Module.Dual F V)) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  have hd : Module.finrank F (Module.Dual F V) = 3 := Subspace.dual_finrank_eq.trans dim
  rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank F _ hd]
  simp only [sum_range_succ, sum_range_zero, Nat.card_eq_fintype_card]
  ring

variable [DecidableEq F] [FiniteDimensional F V]

/-- The forms through one point constitute a projective line. -/
theorem through (dim : Module.finrank F V = 3) (p : ℙ F V) :
    ((univ : Finset (ℙ F (Module.Dual F V))).filter
      (fun l => l.rep p.rep = 0)).card = Fintype.card F + 1 := by
  have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq p.submodule
  rw [p.finrank_submodule, dim] at hr
  have hd : Module.finrank F p.submodule.dualAnnihilator = 2 := by omega
  refine (card_filter_dim p.submodule.dualAnnihilator _ hd ?_).trans ?_
  · intro l
    rw [Submodule.mem_dualAnnihilator, p.submodule_eq]
    change l.rep p.rep = 0 ↔ Submodule.span F {p.rep} ≤ LinearMap.ker l.rep
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  · simp

/-- Two distinct points span a two-dimensional linear subspace whose
annihilator has exactly one projective point. -/
theorem two (dim : Module.finrank F V = 3) (p q : ℙ F V) (h : p ≠ q) :
    ((univ : Finset (ℙ F (Module.Dual F V))).filter
      (fun l => l.rep p.rep = 0 ∧ l.rep q.rep = 0)).card = 1 := by
  let W := Submodule.span F ({p.rep, q.rep} : Set V)
  have hw : Module.finrank F W = 2 := by
    unfold W
    rw [← Matrix.range_cons_cons_empty p.rep q.rep ![]]
    simp [finrank_span_eq_card (Projectivization.linearIndependent_pair_iff_ne.mpr h)]
  have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [hw, dim] at hr
  have hd : Module.finrank F W.dualAnnihilator = 1 := by omega
  refine (card_filter_dim W.dualAnnihilator _ hd ?_).trans ?_
  · intro l
    rw [Submodule.mem_dualAnnihilator]
    change _ ↔ Submodule.span F ({p.rep, q.rep} : Set V) ≤ LinearMap.ker l.rep
    rw [Submodule.span_le]
    simp [Set.insert_subset_iff, LinearMap.mem_ker]
  · simp

end Quartic.Pencil
end


/- File PrimeAverage.lean -/
section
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
end


/- File PrimeWeight.lean -/
section
/-! Transfer of a dyadic prime reciprocal lower bound to the finite
prime-averaging cost on the parametrized scales P = n^j. -/
set_option autoImplicit false
open Filter Finset
namespace Quartic.PrimeWeight

theorem logCost (c : ℝ) (hc : 0 < c) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, 32 * (Real.log ((n^j : ℕ) : ℝ))^2 ≤ c^2 * n := by
  have h := ((Real.isLittleO_pow_log_id_atTop (n := 2)).const_mul_left
    (32 * (j:ℝ)^2)).def (sq_pos_of_pos hc)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with n hn
  change ‖32 * (j:ℝ)^2 * (Real.log (n:ℝ))^2‖ ≤ c^2 * ‖(n:ℝ)‖ at hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  rw [Nat.cast_pow, Real.log_pow, mul_pow, ← mul_assoc]
  exact hn

theorem bound (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop,
    c ≤ Real.log (P:ℝ) * (∑ p ∈ (Finset.Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p))
    (j : ℕ) (hj : 0 < j) :
    ∀ᶠ n : ℕ in atTop,
      let P := n^j
      let W := ∑ p ∈ (Finset.Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p
      0 < W ∧ 32/W^2 ≤ (n:ℝ) := by
  obtain ⟨c,hc,hw⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1, logCost c hc j] with n hn hn₁ hl
  let P := n^j
  let W := ∑ p ∈ (Icc P (2*P)).filter Nat.Prime, (1:ℝ)/p
  have hp : 1 ≤ P := hn₁.trans (Nat.le_self_pow hj.ne' n)
  have hw' : c ≤ Real.log (P:ℝ) * W := hN P (hn.trans (Nat.le_self_pow hj.ne' n))
  have hW : 0 < W :=
    pos_of_mul_pos_right (hc.trans_le hw') (Real.log_nonneg (by exact_mod_cast hp))
  change 0 < W ∧ 32/W^2 ≤ (n:ℝ)
  refine ⟨hW, (div_le_iff₀ (sq_pos_of_pos hW)).mpr ?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hc)
  calc
    32*c^2 ≤ 32 * (Real.log (P:ℝ) * W)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hw' _) (by norm_num)
    _ = 32 * (Real.log (P:ℝ))^2 * W^2 := by ring
    _ ≤ c^2 * (n:ℝ) * W^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg W)
    _ = _ := by ring

end Quartic.PrimeWeight
end


/- File Assembly.lean -/
section
/-! Explicit finite assembly of the squarefree route to Proposition 3.
The only counting hypothesis is the individual translated-box bound, with
the same U for every admissible level and index. No reciprocal-sum, divisor
or fibre bound is a hypothesis. The parameters j and R are freely chosen
with j positive and R^j at least T. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Finset Quartic.Layer Quartic.BoxCost
namespace Quartic.Assembly

/- The next two proofs are adapted directly from supportCount and radicalFibre
in independent-quartic-20261211/progression/Progression.lean. Here we use
Layer.goodRad, whose definition is identical to the progression version. -/
/-- A fixed support of primes can only generate a small number of moduli.
Factor n as u*v^k by dividing each prime exponent with remainder. -/
theorem supportCount {T W k : ℕ} (hw : W ≠ 0) (hk : 0 < k)
    (S : Finset ℕ) (h : ∀ n ∈ S, n ≠ 0 ∧ n ≤ T^k ∧ n.primeFactors ⊆ W.primeFactors) :
    S.card ≤ (W^k).divisors.card * (T+1) := by
  let grid := (W^k).divisors ×ˢ range (T+1)
  let enc : ℕ × ℕ → ℕ := fun p => p.1 * p.2 ^ k
  have hsub : S ⊆ grid.image enc := by
    intro n hn
    obtain ⟨nz,nb,ns⟩ := h n hn
    let u := ∏ p ∈ n.primeFactors, p^(n.factorization p % k)
    let v := ∏ p ∈ n.primeFactors, p^(n.factorization p / k)
    have parts : u * v^k = n := by
      unfold u v
      rw [← prod_pow, ← prod_mul_distrib]
      apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization nz).symm
      apply prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add, Nat.mul_comm (n.factorization p / k), Nat.mod_add_div]
    have udvd : u ∣ W^k := by
      have pr := (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) ns).trans
        (Nat.prod_primeFactors_dvd W)
      apply dvd_trans _ (pow_dvd_pow_of_dvd pr k)
      rw [← prod_pow]
      exact prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow _ (Nat.mod_lt _ hk).le)
    have vbound : v^k ≤ T^k :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
        (show v^k ∣ n from ⟨u, by rw [mul_comm, parts]⟩)).trans nb
    have vin := (Nat.pow_le_pow_iff_left hk.ne').mp vbound
    exact mem_image.mpr ⟨(u,v),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨udvd,pow_ne_zero _ hw⟩,mem_range.mpr (by simpa using vin)⟩,parts⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp [grid]))


/-- Uniform fibre bound for the exact map n ↦ product of distinct primes of n
outside the excluded set. In applications, n is the absolute value of a slice. -/
theorem radicalFibre {T E k b : ℕ} (he : E ≠ 0) (hb : b ≠ 0) (hk : 0 < k)
    (S : Finset ℕ) (h : ∀ n ∈ S, n ≠ 0 ∧ n ≤ T^k ∧ goodRad n E = b) :
    S.card ≤ ((E*b)^k).divisors.card * (T+1) := by
  apply supportCount (mul_ne_zero he hb) hk
  intro n hn
  obtain ⟨hn0,hs,rad⟩ := h n hn
  refine ⟨hn0,hs,?_⟩
  intro p hp
  refine Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, ?_,mul_ne_zero he hb⟩
  by_cases hd : p ∣ E
  · exact dvd_mul_of_dvd_left hd b
  · have hd' : p ∣ goodRad n E := by
      exact dvd_prod_of_mem (fun i : ℕ => i) (mem_filter.mpr ⟨hp,hd⟩)
    exact dvd_mul_of_dvd_right (rad ▸ hd') E


/-- Explicit maximal divisor count on [1,M]. -/
def maxTau (M : ℕ) : ℕ := (Icc 1 M).sup fun n => n.divisors.card

theorem maxTau_bound {n M : ℕ} (hn : 0 < n) (hm : n ≤ M) :
    n.divisors.card ≤ maxTau M :=
  le_sup (f := fun a : ℕ => a.divisors.card) (mem_Icc.mpr ⟨hn,hm⟩)

/-- A finite bound for the largest fibre among the moduli actually used. -/
theorem fibre_bound {T E R j : ℕ} (he : E ≠ 0) (hj : 0 < j) (hr : T ≤ R^j)
    {u : ℕ} (hu : u ∈ Icc 1 T) :
    ((Icc 1 T).filter fun n => goodRad n E = u).card ≤ maxTau ((E*T)^j) * (R+1) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
  have h₃ : u ≠ 0 := by omega
  refine (radicalFibre (T := R) he h₃ hj _ ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro n hn
    obtain ⟨hn',eq⟩ := mem_filter.mp hn
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn'
    exact ⟨by omega, hn₂.trans hr, eq⟩
  · exact maxTau_bound (Nat.pos_of_ne_zero (pow_ne_zero _ (mul_ne_zero he h₃)))
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left E h₂) j)

variable {α : Type*}

/-- Sum over the actual solution pairs. The three labels are the two signs
of a positive index and the level zero. The latter uses every index. -/
theorem assemble (A : Finset α) (G : Finset ℕ) (C L : α → ℤ)
    {T E R j k : ℕ} {X Y Z U : ℝ}
    (hg : G.card ≤ T) (hl : ∀ z ∈ A, (L z).natAbs ≤ T)
    (he : E ≠ 0) (hj : 0 < j) (hr : T ≤ R^j) (hk : T ≤ 2^k)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hX : X ≤ T) (hY : Y ≤ T) (hZ : Z ≤ T) (hu : 0 ≤ U)
    (hbox : ∀ n ∈ Icc 1 T, ∀ t : ℤ, t = n ∨ t = -(n : ℤ) ∨ t = 0 →
      (level A C L t (goodRad n E) : ℝ) ≤ U * cost (goodRad n E) X Y Z) :
    (((A ×ˢ G).filter fun q => C q.1 + (q.2 : ℤ)^2 * L q.1 = 0).card : ℝ) ≤
    3 * U * (maxTau T * (4 * (X*Y*Z) * (maxTau ((E*T)^j) * ((R : ℝ)+1)) * (k+1)
      + 4 * (T : ℝ)^2)) := by
  let b := fun n => goodRad n E
  have hb : ∀ n ∈ Icc 1 T, b n ∣ n := fun n _ => (goodRad_spec n E).1
  have hτ : ∀ n ∈ Icc 1 T, ((b n).divisors.card : ℝ) ≤ maxTau T := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    obtain ⟨h₃,h₄⟩ := goodRad_bounds h₁ E
    exact Nat.cast_le.mpr (maxTau_bound h₃ (h₄.trans h₂))
  have hf : ∀ u ∈ Icc 1 T, (((Icc 1 T).filter fun n => b n = u).card : ℝ) ≤
      maxTau ((E*T)^j) * ((R : ℝ)+1) := by
    intro u h
    exact_mod_cast fibre_bound he hj hr h
  have hc := levelCost b hx hy hz hX hY hZ hb (by positivity) hτ (by positivity) hf hk
  apply (Nat.cast_le (α := ℝ) |>.mpr (squarefree_layers A G C L T E hg hl)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 3 * U))
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro n hn
  rw [Nat.cast_add, Nat.cast_add]
  have hp := hbox n hn n (Or.inl rfl)
  have hm := hbox n hn (-(n : ℤ)) (Or.inr (Or.inl rfl))
  have ho := hbox n hn 0 (Or.inr (Or.inr rfl))
  dsimp only [b]
  linarith only [hp, hm, ho]

end Quartic.Assembly
end


/- File Reindex.lean -/
section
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
end


/- File Centered.lean -/
section
/-! Concrete frequency form of centered Cauchy–Schwarz for the quartic shifts.
No hypothesis on the support or the size of a divisor fibre is required. -/
set_option autoImplicit false
open Finset
namespace Quartic.ShiftSupport

theorem freq_bounds {M g : ℕ} {P : Finset ℕ} {u : ℕ × ℕ} (h : u ∈ terms M g P) :
    0 ≤ freq g u ∧ freq g u ≤ (M : ℤ)^4 := by
  have hle : (u.2 : ℤ) + (g : ℤ)*u.1 ≤ (M : ℤ) := by
    exact_mod_cast (mem_filter.mp h).2.2
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (by positivity : (0 : ℤ) ≤ (g : ℤ)*u.1)) _)
  · exact (sub_le_self _ (by positivity : (0 : ℤ) ≤ (u.2 : ℤ)^4)).trans
      (pow_le_pow_left₀ (by positivity) hle _)

theorem coeff_outside (M g : ℕ) (P : Finset ℕ) (n : ℤ) (h : M^4 < n.natAbs) :
    coeff M g P n = 0 := by
  unfold coeff
  refine sum_eq_zero fun u hu => card_filter_eq_zero_iff.mpr ?_
  intro v hv he
  apply not_le.mpr h
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [Int.natCast_natAbs, Nat.cast_pow, ← he, abs_le]
  obtain ⟨hu₀,hu₁⟩ := freq_bounds hu
  obtain ⟨hv₀,hv₁⟩ := freq_bounds hv
  constructor <;> linarith

theorem centered (M : ℕ) (P G : Finset ℕ) (A : Finset ℤ) :
    ∑ n ∈ A.erase 0, (∑ g ∈ G, (coeff M g P n : ℝ)) ^ 2 ≤
    (tauCap M : ℝ) * ∑ g ∈ G, ∑ n ∈ A.erase 0, (coeff M g P n : ℝ)^2 := by
  rw [sum_comm (s := G), mul_sum]
  refine sum_le_sum ?_
  intro n hn
  by_cases ho : M^4 < n.natAbs
  · simp [coeff_outside M _ P n ho]
  have ht : n.natAbs.divisors.card ≤ tauCap M := by
    exact le_sup (f := fun a : ℕ => a.divisors.card)
      (mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt ho)))
  let u := G.filter (fun g => coeff M g P n ≠ 0)
  have hu : u ⊆ G := filter_subset ..
  have hdiv : u ⊆ n.natAbs.divisors := by
    intro g hg
    have hd := support M g P n (mem_filter.mp hg).2
    exact Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hd,
      mt Int.natAbs_eq_zero.mp (mem_erase.mp hn).1⟩
  have hcard : (u.card : ℝ) ≤ (tauCap M : ℝ) := by
    exact_mod_cast (card_le_card hdiv).trans ht
  have he : ∑ g ∈ u, (coeff M g P n : ℝ) = ∑ g ∈ G, (coeff M g P n : ℝ) := by
    apply sum_subset hu
    intro g hg hgu
    have hc : coeff M g P n = 0 := by
      by_contra hne
      exact hgu (mem_filter.mpr ⟨hg,hne⟩)
    simp [hc]
  rw [← he]
  refine (sq_sum_le_card_mul_sum_sq (s := u) (f := fun g => (coeff M g P n : ℝ))).trans ?_
  exact mul_le_mul hcard
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

end Quartic.ShiftSupport
end


/- File Good.lean -/
section
/-! Good primes for a signed diagonal quartic tuple. The explicit excluded
integer controls every coordinate permutation at once. -/
set_option autoImplicit false
open Finset
namespace Quartic.Good

def avoid {F : Type} [Field F] (a : Fin 4 → F) : Prop :=
  ∀ σ : Equiv.Perm (Fin 4),
    ¬ ((a (σ 0)^8 = a (σ 2)^8 ∧ a (σ 1)^8 = a (σ 3)^8) ∨
       (a (σ 0)^8 = a (σ 3)^8 ∧ a (σ 1)^8 = a (σ 2)^8))

def signed {R : Type} [CommRing R] (a : Fin 4 → R) (s : Fin 4 → Bool) : R :=
  ∑ i, if s i then a i^4 else -(a i^4)

def E (a : Fin 4 → ℤ) : ℕ :=
  6 * (∏ i, (a i).natAbs) * ∏ s : Fin 4 → Bool, (signed a s).natAbs

theorem flip {F : Type} [Field F] {u v : F} (h : u^8 = v^8) :
    ∃ t : Bool, (if t then v^4 else -(v^4)) = -(u^4) := by
  rcases Quartic.Split.signs h with e | e
  · exact ⟨false, by simp [e]⟩
  · exact ⟨true, by simp [e]⟩

theorem avoid_of_signed {F : Type} [Field F] (a : Fin 4 → F)
    (h : ∀ s : Fin 4 → Bool, signed a s ≠ 0) : avoid a := by
  intro σ hp
  have impossible (u v : Bool)
      (h₂ : (if u then a (σ 2)^4 else -(a (σ 2)^4)) +
        (if v then a (σ 3)^4 else -(a (σ 3)^4)) = -(a (σ 0)^4 + a (σ 1)^4)) :
      False := by
    let s : Fin 4 → Bool := fun i => if i = 2 then u else if i = 3 then v else true
    apply h (fun j => s (σ.symm j))
    unfold signed
    rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
    simp only [Equiv.symm_apply_apply, s]
    simp [add_assoc] at h₂ ⊢
    rw [h₂]
    ring
  rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · obtain ⟨u, hu⟩ := flip h₁
    obtain ⟨v, hv⟩ := flip h₂
    exact impossible u v (by rw [hu, hv]; ring)
  · obtain ⟨v, hv⟩ := flip h₁
    obtain ⟨u, hu⟩ := flip h₂
    exact impossible u v (by rw [hu, hv]; ring)

theorem cast_signed (a : Fin 4 → ℤ) {R : Type} [CommRing R] (s : Fin 4 → Bool) :
    ((signed a s : ℤ) : R) = signed (fun i => (a i : R)) s := by
  unfold signed
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem good (a : Fin 4 → ℤ) {r : ℕ} [Fact r.Prime] (hr : ¬ r ∣ E a) :
    (6 : ZMod r) ≠ 0 ∧ (∀ i, (a i : ZMod r) ≠ 0) ∧
      avoid (fun i => (a i : ZMod r)) := by
  have unit (n : ℤ) (hd : n.natAbs ∣ E a) : (n : ZMod r) ≠ 0 := by
    intro e
    exact hr ((Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mp e)).trans hd)
  refine ⟨?_, ?_, avoid_of_signed _ ?_⟩
  · have hd : (6 : ℤ).natAbs ∣ E a := by
      unfold E
      exact dvd_mul_of_dvd_left (dvd_mul_right 6 _) _
    simpa using unit 6 hd
  · intro i
    apply unit
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => (a j).natAbs) (mem_univ i)) _) _
  · intro s
    rw [← cast_signed]
    apply unit
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t => (signed a t).natAbs) (mem_univ s)) _

theorem E_pos (a : Fin 4 → ℤ) (ha : ∀ i, a i ≠ 0)
    (hs : ∀ s : Fin 4 → Bool, signed a s ≠ 0) : 0 < E a := by
  unfold E
  exact Nat.mul_pos (Nat.mul_pos (by decide)
    (prod_pos fun i _ => Int.natAbs_pos.mpr (ha i)))
    (prod_pos fun s _ => Int.natAbs_pos.mpr (hs s))

theorem E_bound (a : Fin 4 → ℤ) {B : ℕ} (ha : ∀ i, (a i).natAbs ≤ B) :
    E a ≤ 6 * B^4 * (4 * B^4)^16 := by
  have hs (s : Fin 4 → Bool) : (signed a s).natAbs ≤ 4 * B^4 := by
    unfold signed
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin 4, B^4 := by
        apply sum_le_sum
        intro i _
        split <;> simpa [Int.natAbs_pow] using Nat.pow_le_pow_left (ha i) 4
      _ = _ := by simp
  unfold E
  calc
    _ ≤ 6 * (∏ _i : Fin 4, B) * ∏ _s : Fin 4 → Bool, (4 * B^4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 6 (prod_le_prod fun i _ => ha i))
        (prod_le_prod fun s _ => hs s)
    _ = _ := by simp

end Quartic.Good
end


/- File Incidence.lean -/
section
/-! Positive kernels obtained from projective incidence data.
The two counting identities and point/line bounds are explicit inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset
noncomputable section
namespace Quartic.Kernel
variable {α β γ ι : Type*}

def eqK [DecidableEq β] (f : α → β) : K α := fun x y => if f x = f y then 1 else 0

theorem eqGram [Fintype β] [DecidableEq β] (f : α → β) : Gram (eqK f) := by
  let w (i : β) (x : α) : ℝ := if f x = i then 1 else 0
  convert Gram.sum univ (fun i => fun x y => w i x * w i y)
    (fun i _ => Gram.atom (w i)) using 1
  funext x y
  simp [eqK,w,Finset.sum_apply,eq_comm]

def plane [DecidableEq β] (r : ℝ) (f : α → β) : K α :=
  fun x y => r * eqK f x y - 1

theorem planeGram [Fintype β] [DecidableEq β] {r : ℝ}
    (hr : 0 < r) (hn : (Fintype.card β : ℝ) = r) (f : α → β) :
    Gram (plane r f) := by
  let w (i : β) (x : α) : ℝ := if f x = i then 1 else 0
  let v (i : β) (x : α) : ℝ := r * w i x - 1
  have a (x : α) : ∑ i, w i x = 1 := by simp [w]
  have e (x y : α) : ∑ i, w i x * w i y = eqK f x y := by
    simp [eqK,w,eq_comm]
  have h := Gram.sum univ (fun i => fun x y => v i x * v i y)
    (fun i _ => Gram.atom (v i))
  convert Gram.scale (1/r) (by positivity) h using 1
  funext x y
  have b (i : β) : v i x * v i y =
      r^2 * (w i x * w i y) - r*w i x - r*w i y + 1 := by unfold v; ring
  simp only [Finset.sum_apply, b, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, e,
    a, sum_const, card_univ, nsmul_eq_mul, hn, plane]
  field_simp
  ring

/-- r is the field size. R is reduction of a triple, and f i is a linear
form representing a projective line. u i counts the selected points on it. -/
theorem localGram [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β]
    (A : K α) (R : α → γ) (s : Finset ι) (f : ι → α → β) (u : ι → ℝ)
    {r U : ℝ} (hr : 1 ≤ r) (hn : (Fintype.card β : ℝ) = r)
    (hu : 0 ≤ U) (hU : U ≤ 6*r) (hu₁ : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 3)
    (allPlanes : ∀ x y, ∑ i ∈ s, plane r (f i) x y = r^3 * eqK R x y - 1)
    (weighted : ∀ x y, ∑ i ∈ s, u i * plane r (f i) x y =
      r^2 * A x y + r^2 * (U-1) * eqK R x y - U) :
    Dominates (fun x y => 10*r*eqK R x y + 10/r) A := by
  have hp : 0 < r := by linarith
  have h (t : ℝ) (ht : t = 1 ∨ t = -1) :
      Gram (fun x y => 10*r*eqK R x y + 10/r + t*A x y) := by
    have hc : 0 ≤ 7*r^3 + t*r^2*(1-U) := by
      rw [show 7*r^3 + t*r^2*(1-U) = r^2*(7*r + t*(1-U)) by ring]
      apply mul_nonneg (sq_nonneg r)
      rcases ht with rfl|rfl <;> linarith
    have hd : 0 ≤ 10*r + 3 + t*U := by rcases ht with rfl|rfl <;> linarith
    have he (i : ι) (hi : i ∈ s) : 0 ≤ 3 + t*u i := by
      obtain ⟨h₁,h₂⟩ := hu₁ i hi
      rcases ht with rfl|rfl <;> linarith
    have hg := ((Gram.scale _ hc (eqGram R)).add (Gram.scale _ hd unitGram)).add
      (Gram.sum s (fun i x y => (3+t*u i) * plane r (f i) x y)
        (fun i hi => Gram.scale _ (he i hi) (planeGram hp hn (f i))))
    convert Gram.scale (1/r^2) (by positivity) hg using 1
    funext x y
    have hs : ∑ i ∈ s, (3+t*u i) * plane r (f i) x y =
        3*(r^3*eqK R x y - 1) + t*(r^2*A x y + r^2*(U-1)*eqK R x y - U) := by
      rw [← allPlanes, ← weighted, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    simp only [Pi.add_apply, Pi.one_apply, Finset.sum_apply, hs]
    field_simp
    ring
  constructor
  · change Gram (fun x y => 10*r*eqK R x y + 10/r + A x y)
    simpa only [one_mul] using h 1 (Or.inl rfl)
  · change Gram (fun x y => 10*r*eqK R x y + 10/r - A x y)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h (-1) (Or.inr rfl)

end Quartic.Kernel
end
end


/- File Grid.lean -/
section
/-! Ordered grid differences in three dimensions. Triangular lower bounds and
the congruence estimate are consequences of one-dimensional pair counting. -/
set_option autoImplicit false
open Finset
namespace Quartic.Grid

abbrev Index := ℕ × ℕ × ℕ
abbrev Vec := ℤ × ℤ × ℤ

def grid (X Y Z : ℕ) : Finset Index :=
  range X ×ˢ (range Y ×ˢ range Z)

def delta (c : Vec) (p : Index × Index) : Vec :=
  (c.1 + ((p.1.1 : ℤ) - p.2.1), c.2.1 + ((p.1.2.1 : ℤ) - p.2.2.1),
   c.2.2 + ((p.1.2.2 : ℤ) - p.2.2.2))

abbrev multiple (q : ℕ) (p : Index × Index) : Prop :=
  (q : ℤ) ∣ (p.1.1 : ℤ) - p.2.1 ∧
  (q : ℤ) ∣ (p.1.2.1 : ℤ) - p.2.2.1 ∧
  (q : ℤ) ∣ (p.1.2.2 : ℤ) - p.2.2.2

/-- Pair the coordinates before applying one-dimensional predicates. -/
theorem factor_card (X Y Z : ℕ) (P Q R : ℕ × ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] :
    ((grid X Y Z ×ˢ grid X Y Z).filter fun p =>
      P (p.1.1,p.2.1) ∧ Q (p.1.2.1,p.2.2.1) ∧ R (p.1.2.2,p.2.2.2)).card =
    ((range X ×ˢ range X).filter P).card *
      (((range Y ×ˢ range Y).filter Q).card * ((range Z ×ˢ range Z).filter R).card) := by
  rw [← card_product, ← card_product]
  refine card_nbij'
    (fun p => ((p.1.1,p.2.1), (p.1.2.1,p.2.2.1), (p.1.2.2,p.2.2.2)))
    (fun t => ((t.1.1,t.2.1.1,t.2.2.1), (t.1.2,t.2.1.2,t.2.2.2)))
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p hp
    simp only [grid, mem_coe, mem_filter, mem_product] at hp ⊢
    tauto
  · intro p hp
    simp only [grid, mem_coe, mem_filter, mem_product] at hp ⊢
    tauto

theorem single_lower (X Y Z : ℕ) (c z : Vec)
    (hx : 2 * (z.1 - c.1).natAbs ≤ X) (hy : 2 * (z.2.1 - c.2.1).natAbs ≤ Y)
    (hz : 2 * (z.2.2 - c.2.2).natAbs ≤ Z) :
    X * Y * Z ≤ 8 * ((grid X Y Z ×ˢ grid X Y Z).filter fun p => delta c p = z).card := by
  let P := fun p : ℕ × ℕ => c.1 + ((p.1 : ℤ) - p.2) = z.1
  let Q := fun p : ℕ × ℕ => c.2.1 + ((p.1 : ℤ) - p.2) = z.2.1
  let R := fun p : ℕ × ℕ => c.2.2 + ((p.1 : ℤ) - p.2) = z.2.2
  have hf : ((grid X Y Z ×ˢ grid X Y Z).filter fun p => delta c p = z) =
      ((grid X Y Z ×ˢ grid X Y Z).filter fun p =>
        P (p.1.1,p.2.1) ∧ Q (p.1.2.1,p.2.2.1) ∧ R (p.1.2.2,p.2.2.2)) := by
    apply filter_congr
    intro p _
    simp only [delta, Prod.ext_iff, P, Q, R]
  rw [hf, factor_card]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Triangle.translated_lower _ _ _ hx)
    (Triangle.translated_lower _ _ _ hy)) (Triangle.translated_lower _ _ _ hz)).trans ?_
  unfold P Q R
  exact le_of_eq (by ring)

theorem translated_lower (X Y Z : ℕ) (c : Vec) (S : Finset Vec)
    (hs : ∀ z ∈ S, 2 * (z.1 - c.1).natAbs ≤ X ∧ 2 * (z.2.1 - c.2.1).natAbs ≤ Y ∧
      2 * (z.2.2 - c.2.2).natAbs ≤ Z) :
    X * Y * Z * S.card ≤
      8 * ((grid X Y Z ×ˢ grid X Y Z).filter fun p => delta c p ∈ S).card := by
  rw [← sum_card_fiberwise_eq_card_filter, mul_sum, Nat.mul_comm (X*Y*Z),
    ← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun z hz => single_lower X Y Z c z (hs z hz).1
    (hs z hz).2.1 (hs z hz).2.2

theorem dvd_card_bound (X Y Z q : ℕ) :
    q^3 * ((grid X Y Z ×ˢ grid X Y Z).filter (multiple q)).card ≤
    X * Y * Z * (X+q) * (Y+q) * (Z+q) := by
  let P := fun p : ℕ × ℕ => (q : ℤ) ∣ (p.1 : ℤ) - p.2
  rw [show ((grid X Y Z ×ˢ grid X Y Z).filter (multiple q)).card =
        _ from factor_card X Y Z P P P]
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Triangle.dvd_card_bound X q)
    (Triangle.dvd_card_bound Y q)) (Triangle.dvd_card_bound Z q)
  unfold P
  convert h using 1 <;> ring

end Quartic.Grid
end


/- File LatticeReduce.lean -/
section
/-! A uniform rank-three basis bound in the integer lattice. A simultaneous
upper-triangular basis change reduces all three projected entries and
preserves the potential. Testing two permutation matrices at the minimum
gives the two comparisons needed by the scalar estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Finset
namespace Quartic.LatticeReduce

def shear (k m n : ℤ) : Mat := !![1,k,n; 0,1,m; 0,0,1]
def swap01 : Mat := !![0,1,0; 1,0,0; 0,0,1]
def swap12 : Mat := !![1,0,0; 0,0,1; 0,1,0]

theorem shear_unit (k m n : ℤ) : IsUnit (shear k m n).det := by
  simp [Matrix.det_fin_three, shear]

theorem swap01_unit : IsUnit swap01.det := by
  simp [Matrix.det_fin_three, swap01]

theorem swap12_unit : IsUnit swap12.det := by
  simp [Matrix.det_fin_three, swap12]

/-- The diagonal, leading area and three triangular coordinates after shearing. -/
theorem shear_effect (B : Frame) (k m n : ℤ) :
    let M := gram B
    let N := gram (B * shear k m n)
    N 0 0 = M 0 0 ∧
    area N = area M ∧
    N 0 1 = M 0 1 + M 0 0 * k ∧
    N 0 2 = M 0 2 + M 0 1 * m + M 0 0 * n ∧
    cross N = cross M + area M * m := by
  dsimp only
  rw [gram_mul]
  simp [area, cross, Matrix.mul_apply, Fin.sum_univ_three, shear, gram_symm B 1 0]
  repeat' first | apply And.intro | ring1

structure Small (M : Mat) : Prop where
  d : |2 * M 0 1| ≤ M 0 0
  e : |2 * M 0 2| ≤ M 0 0
  f : |2 * cross M| ≤ area M

/-- Choose the three shear entries in the order k, m, n. -/
theorem make_small (B : Frame) (hd : 0 < (gram B).det) :
    ∃ W : Mat, IsUnit W.det ∧ cost (gram (B * W)) = cost (gram B) ∧
      Small (gram (B * W)) := by
  have ha := diag_pos B hd 0
  obtain ⟨k,hk⟩ := choose_integer _ (gram B 0 1) ha
  obtain ⟨m,hm⟩ := choose_integer _ (cross (gram B)) (area_pos B hd)
  obtain ⟨n,hn⟩ := choose_integer _ (gram B 0 2 + gram B 0 1 * m) ha
  obtain ⟨h00,hA,h01,h02,hf⟩ := shear_effect B k m n
  refine ⟨shear k m n, shear_unit k m n, ?_, ⟨?_, ?_, ?_⟩⟩
  · unfold cost
    rw [h00,hA]
  · rw [h01,h00]
    exact hk
  · rw [h02,h00]
    exact hn
  · rw [hf,hA]
    exact hm

theorem swap01_cost (B : Frame) :
    cost (gram (B*swap01)) = gram B 1 1 * area (gram B) := by
  rw [gram_mul]
  simp [cost, area, Matrix.mul_apply, Fin.sum_univ_three, swap01, gram_symm B 1 0]
  left
  ring

theorem swap12_cost (B : Frame) :
    cost (gram (B*swap12)) = gram B 0 0 * (gram B 0 0 * gram B 2 2 - gram B 0 2 ^ 2) := by
  rw [gram_mul]
  simp [cost, area, Matrix.mul_apply, Fin.sum_univ_three, swap12]

theorem product_bound (B : Frame) (hd : 0 < (gram B).det)
    (hm : minimal B) (hs : Small (gram B)) :
    (∏ j, ∑ i, (B i j)^2) ≤ 8 * (gram B).det := by
  have hh := hm swap01 swap01_unit
  rw [swap01_cost] at hh
  have hj := hm swap12 swap12_unit
  rw [swap12_cost] at hj
  have ha := diag_pos B hd 0
  have hA := area_pos B hd
  have hab : gram B 0 0 ≤ gram B 1 1 := le_of_mul_le_mul_right hh hA
  have hAC : area (gram B) ≤ gram B 0 0 * gram B 2 2 - gram B 0 2 ^ 2 :=
    le_of_mul_le_mul_left hj ha
  rw [Fin.prod_univ_three, ← gram_diag, ← gram_diag, ← gram_diag]
  exact scalar (gram B 0 0) (gram B 1 1) (gram B 2 2) (gram B 0 1)
    (gram B 0 2) (gram B 1 2) _ ha hA hd (det_identity B) hab hAC hs.d hs.e hs.f

/-- An integral basis change, invertible over the integers, with a uniform
product of squared lengths. The determinant hypothesis is the only input. -/
theorem reduce (B : Matrix (Fin 4) (Fin 3) ℤ) (hd : 0 < (Bᵀ * B).det) :
    ∃ U U' : Matrix (Fin 3) (Fin 3) ℤ, U * U' = 1 ∧ U' * U = 1 ∧
      (∏ j, ∑ i, ((B * U) i j)^2) ≤ 8 * (Bᵀ * B).det := by
  obtain ⟨V,hV,hmin⟩ := choose_min B
  have h1 : 0 < (gram (B*V)).det := by rw [gram_det B V hV]; exact hd
  obtain ⟨W,hW,he,hs⟩ := make_small _ h1
  have h2 : 0 < (gram (B*V*W)).det := by rw [gram_det _ W hW]; exact h1
  have hp := product_bound _ h2 (stay_min _ _ hW hmin he) hs
  have hU : IsUnit (V*W).det := by rw [Matrix.det_mul]; exact hV.mul hW
  refine ⟨V*W, (V*W)⁻¹, Matrix.mul_nonsing_inv _ hU, Matrix.nonsing_inv_mul _ hU, ?_⟩
  rw [gram_det _ W hW, gram_det _ V hV, Matrix.mul_assoc] at hp
  exact hp

end Quartic.LatticeReduce
end


/- File NoLine.lean -/
section
/-! A direct argument over the base field, without an algebraic closure.
The four evaluations at u, v, u+v, u-v suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset
namespace Quartic.NoLine
open Secant
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem mixed (a b c d x y z w : F) (h6 : (6:F) ≠ 0)
    (u : a+c*x^3+d*y^3=0) (v : b+c*z^3+d*w^3=0)
    (plus : a+b+c*(x+z)^3+d*(y+w)^3=0)
    (minus : a-b+c*(x-z)^3+d*(y-w)^3=0) :
    c*x^2*z+d*y^2*w=0 ∧ c*x*z^2+d*y*w^2=0 := by
  constructor
  · apply mul_left_cancel₀ h6
    linear_combination plus - minus - 2*v
  · apply mul_left_cancel₀ h6
    linear_combination plus + minus - 2*u

theorem reorder (s : Equiv.Perm (Fin 4)) (z : Fin 4 → F) :
    ∑ i, z i = z (s 0) + z (s 1) + z (s 2) + z (s 3) := by
  rw [← Equiv.sum_comp s z]
  exact Fin.sum_univ_four _

theorem off (dim : Module.finrank F V = 3)
    (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F))
    (h6 : (6:F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    (avoid : ∀ s : Equiv.Perm (Fin 4), ¬ ((a (s 0)^8 = a (s 2)^8 ∧ a (s 1)^8 = a (s 3)^8) ∨
      (a (s 0)^8 = a (s 3)^8 ∧ a (s 1)^8 = a (s 2)^8)))
    (inj : Function.Injective B) (lin : ∀ x, ∑ i, a i^3 * B x i = 0)
    (l : Module.Dual F V) (hl : l ≠ 0) :
    ∃ x, l x = 0 ∧ cubic a B x ≠ 0 := by
  by_contra! on
  obtain ⟨s,u,v,hu,hv,u₀,u₁,v₀,v₁⟩ := Pivot.pivot dim B inj l hl
  have L1 := lin u
  have L2 := lin v
  have C1 := on u hu
  have C2 := on v hv
  have Cp := on (u+v) (by rw [map_add, hu, hv, add_zero])
  have Cm := on (u-v) (by rw [map_sub, hu, hv, sub_zero])
  unfold cubic at C1 C2 Cp Cm
  rw [reorder s] at L1 L2 C1 C2 Cp Cm
  simp [u₀,u₁,v₀,v₁] at L1 L2 C1 C2 Cp Cm
  have hminus : a (s 0)-a (s 1)+a (s 2)*(B u (s 2)-B v (s 2))^3+
      a (s 3)*(B u (s 3)-B v (s 3))^3=0 := by
    linear_combination Cm
  obtain ⟨m₁,m₂⟩ := mixed (a (s 0)) (a (s 1)) (a (s 2)) (a (s 3))
    (B u (s 2)) (B u (s 3)) (B v (s 2)) (B v (s 3)) h6 C1 C2 Cp hminus
  exact avoid s (Split.split _ _ _ _ _ _ _ _ (ha (s 0)) (ha (s 1)) (ha (s 2))
    (ha (s 3)) L1 L2 C1 C2 m₁ m₂)

end Quartic.NoLine
end


/- File WeylShift.lean -/
section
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
end
end


/- File DivisorGrowth.lean -/
section
/-! Subpower growth of the explicit maximum of the number of divisors.
All constants in the prime-power estimate depend on k alone. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter Finset
namespace Quartic.DivisorGrowth
open Assembly

/-- A fixed power of the exponent can be absorbed into a geometric
sequence, uniformly in all nonnegative integer exponents. -/
theorem geometric (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ e : ℕ, (e+1)^k ≤ C * 2^e := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N^k + 2, by omega, ?_⟩
  intro e
  by_cases he : N ≤ e+1
  · have hu : ((↑(e+1) : ℝ)^k) / 2^(e+1) < 1 := hN _ he
    have hlt : (e+1)^k < 2^(e+1) := by
      rw [div_lt_iff₀ (by positivity), one_mul] at hu
      exact_mod_cast hu
    exact hlt.le.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega))
  · exact (Nat.pow_le_pow_left (le_of_not_ge he) k).trans
      ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))

/-- For large primes the local constant is 1. At most 2^k of the
remaining primes can occur in any one factorization. -/
theorem divisorPower (k : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card^k ≤ D * n := by
  obtain ⟨C,hC,hc⟩ := geometric k
  refine ⟨C^(2^k), ?_⟩
  intro n hn
  let price := fun p : ℕ => if p < 2^k then C else 1
  have hprice : ∏ p ∈ n.primeFactors, price p ≤ C^(2^k) := by
    unfold price
    rw [← prod_filter, prod_const]
    refine Nat.pow_le_pow_right hC ?_
    have inc : (n.primeFactors.filter fun p => p < 2^k) ⊆ range (2^k) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    exact (card_le_card inc).trans_eq (card_range _)
  have localBound (p : ℕ) (hp : p ∈ n.primeFactors) (e : ℕ) :
      (e+1)^k ≤ price p * p^e := by
    unfold price
    split
    · exact (hc e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.prime_of_mem_primeFactors hp).two_le _))
    · rename_i large
      rw [one_mul]
      calc
        _ ≤ (2^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
        _ = (2^k)^e := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt large) _
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1)^k := by
      rw [Nat.card_divisors hn.ne', prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, price p * p^(n.factorization p) :=
      prod_le_prod fun p hp => localBound p hp _
    _ ≤ C^(2^k) * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne']
      exact Nat.mul_le_mul_right _ hprice

/-- Passing to the maximum keeps the very same constant. -/
theorem maximumPower (k : ℕ) :
    ∃ D : ℕ, ∀ m : ℕ, 0 < m → (maxTau m)^k ≤ D * m := by
  obtain ⟨D,hD⟩ := divisorPower k
  refine ⟨D, ?_⟩
  intro m hm
  obtain ⟨n,hn,he⟩ := exists_mem_eq_sup (Icc 1 m)
    ⟨m,mem_Icc.mpr ⟨hm,le_rfl⟩⟩ (fun n : ℕ => n.divisors.card)
  unfold maxTau
  rw [he]
  exact (hD n (mem_Icc.mp hn).1).trans (Nat.mul_le_mul_left _ (mem_Icc.mp hn).2)

/-- Uniform in all positive arguments at most n^d for a fixed d.
The extra power n in n^(d+1) absorbs the fixed integer constant. -/
theorem maxTau_pow_le (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (maxTau (n^d) : ℝ) ≤ (n : ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((d : ℝ)+1)/ε)
  have hkpos : 0 < k := by
    exact_mod_cast lt_trans (by positivity : (0 : ℝ) < ((d : ℝ)+1)/ε) hk
  have he : ((d+1 : ℕ) : ℝ) ≤ ε * k := by
    rw [Nat.cast_add, Nat.cast_one, mul_comm]
    exact ((div_lt_iff₀ hε).mp hk).le
  obtain ⟨D,hD⟩ := maximumPower k
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop 1] with n hdn hn
  have hnat : (maxTau (n^d))^k ≤ n^(d+1) :=
    (hD _ (Nat.pow_pos hn)).trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hdn)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hkpos.ne').mp
  calc
    _ ≤ (n : ℝ)^(d+1 : ℕ) := by exact_mod_cast hnat
    _ = (n : ℝ)^((d+1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (n : ℝ)^(ε*k) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) he
    _ = _ := Real.rpow_mul_natCast (by positivity) _ _

theorem maxTau_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (maxTau n : ℝ) ≤ (n : ℝ)^ε := by
  simpa only [pow_one] using maxTau_pow_le 1 ε hε

end Quartic.DivisorGrowth
end


/- File FourthDiff.lean -/
section
/-! Additive energies for fourth powers and their positive shifts.
For each signed nonzero frequency the absolute gap is a divisor.
Strict increase of the fixed-gap difference makes this encoding injective. -/

set_option autoImplicit false
open Finset
namespace Quartic.FourthDiff
open Quartic.Assembly

def energy (S : Finset ℕ) (f : ℕ → ℤ) : ℕ :=
  (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun p =>
    f p.1.1 + f p.1.2 = f p.2.1 + f p.2.2).card

def fibre (S : Finset ℕ) (f : ℕ → ℤ) (n : ℤ) : ℕ :=
  ((S ×ˢ S).filter fun q => f q.1 - f q.2 = n).card

def fourth (x : ℕ) : ℤ := (x : ℤ) ^ 4

def Q (h x : ℕ) : ℤ := fourth (x + h) - fourth x

/-- Ordered pairs with a negative difference reverse to the positive fibre. -/
theorem fibre_neg (S : Finset ℕ) (f : ℕ → ℤ) (n : ℤ) :
    fibre S f (-n) = fibre S f n := by
  unfold fibre
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨x, y⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.swap_prod_mk] at h ⊢
    exact ⟨h.1.symm, by omega⟩
  · rintro ⟨x, y⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.swap_prod_mk] at h ⊢
    exact ⟨h.1.symm, by omega⟩

theorem fibre_zero (S : Finset ℕ) (f : ℕ → ℤ) (hf : StrictMono f) :
    fibre S f 0 = S.card := by
  unfold fibre
  rw [card_filter, sum_product]
  simp only [sub_eq_zero, hf.injective.eq_iff]
  calc
    _ = ∑ _i ∈ S, 1 := sum_congr rfl fun i hi => by simp [hi]
    _ = _ := by simp

/-- Each ordered pair of positive difference determines its positive gap,
which determines the pair uniquely once the frequency is fixed. -/
theorem positive_divisors (S : Finset ℕ) (f : ℕ → ℤ)
    (hf : StrictMono f)
    (hd : ∀ x k : ℕ, (k : ℤ) ∣ f (x + k) - f x)
    (hc : ∀ k, 0 < k → StrictMono (fun x => f (x + k) - f x))
    (n : ℤ) (hn : 0 < n) : fibre S f n ≤ n.natAbs.divisors.card := by
  have gap {x y : ℕ} (e : f x - f y = n) :
      0 < x - y ∧ f (y + (x - y)) - f y = n := by
    have lt := hf.lt_iff_lt.mp (sub_pos.mp (e.symm ▸ hn : 0 < f x - f y))
    exact ⟨Nat.sub_pos_of_lt lt, by rwa [Nat.add_sub_of_le lt.le]⟩
  unfold fibre
  apply card_le_card_of_injOn (fun q => q.1 - q.2)
  · rintro ⟨x,y⟩ hxy
    obtain ⟨_, he⟩ := gap (mem_filter.mp hxy).2
    have hdiv := hd y (x - y)
    rw [he] at hdiv
    refine Nat.mem_divisors.mpr ⟨?_, mt Int.natAbs_eq_zero.mp hn.ne'⟩
    simpa using Int.natAbs_dvd_natAbs.mpr hdiv
  · rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw (he : x - y = z - w)
    obtain ⟨hk, h₁⟩ := gap (mem_filter.mp hxy).2
    obtain ⟨hk', h₂⟩ := gap (mem_filter.mp hzw).2
    rw [← he] at h₂
    have hyw : y = w := (hc _ hk).injective (h₁.trans h₂.symm)
    exact Prod.ext (by omega : x = z) hyw

/-- Both signs, with the height restriction imposed only on S. -/
theorem fibre_bound (S : Finset ℕ) (f : ℕ → ℤ) (T : ℕ)
    (hf : StrictMono f)
    (hd : ∀ x k : ℕ, (k : ℤ) ∣ f (x + k) - f x)
    (hc : ∀ k, 0 < k → StrictMono (fun x => f (x + k) - f x))
    (hs : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ (T : ℤ))
    (n : ℤ) (hn : n ≠ 0) : fibre S f n ≤ maxTau T := by
  have pos (m : ℤ) (hm : 0 < m) : fibre S f m ≤ maxTau T := by
    by_cases h : fibre S f m = 0
    · exact h.le.trans (Nat.zero_le _)
    obtain ⟨⟨x,y⟩, hxy⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hmem, he⟩ := mem_filter.mp hxy
    have hx := (hs x (mem_product.mp hmem).1).2
    have hy := (hs y (mem_product.mp hmem).2).1
    have hle : m ≤ (T : ℤ) := he ▸ (sub_le_self _ hy).trans hx
    exact (positive_divisors S f hf hd hc m hm).trans
      (maxTau_bound (by omega) (by omega))
  rcases hn.lt_or_gt with hl | hg
  · rw [← fibre_neg]
    exact pos _ (neg_pos.mpr hl)
  · exact pos _ hg

/-- Count the same quadruples by moving one summand across each side. -/
theorem energy_eq (S : Finset ℕ) (f : ℕ → ℤ) :
    energy S f = ∑ p ∈ S ×ˢ S, fibre S f (f p.1 - f p.2) := by
  let P := S ×ˢ S
  calc
    _ = ((P ×ˢ P).filter fun q =>
        f q.2.1 - f q.2.2 = f q.1.1 - f q.1.2).card := by
      unfold energy
      refine card_nbij' (fun q => ((q.1.1,q.2.1),(q.2.2,q.1.2)))
        (fun q => ((q.1.1,q.2.2),(q.1.2,q.2.1))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      · intro q h
        simp only [P, mem_coe, mem_filter, mem_product] at h ⊢
        exact ⟨⟨⟨h.1.1.1,h.1.2.1⟩,⟨h.1.2.2,h.1.1.2⟩⟩, by omega⟩
      · intro q h
        simp only [P, mem_coe, mem_filter, mem_product] at h ⊢
        exact ⟨⟨⟨h.1.1.1,h.1.2.2⟩,⟨h.1.1.2,h.1.2.1⟩⟩, by omega⟩
    _ = _ := by
      rw [card_filter, sum_product]
      simp only [fibre, card_filter, P]

theorem energy_bound (S : Finset ℕ) (f : ℕ → ℤ) (K : ℕ)
    (hf : StrictMono f) (h : ∀ n, n ≠ 0 → fibre S f n ≤ K) :
    energy S f ≤ (1 + K) * S.card ^ 2 := by
  rw [energy_eq]
  calc
    _ ≤ ∑ p ∈ S ×ˢ S, ((if p.1 = p.2 then S.card else 0) + K) := by
      refine sum_le_sum fun p _ => ?_
      by_cases e : p.1 = p.2
      · rw [ite_eq_left e, e, sub_self, fibre_zero S f hf]
        exact Nat.le_add_right _ _
      · rw [ite_eq_right e, zero_add]
        exact h _ (sub_ne_zero.mpr (hf.injective.ne e))
    _ = _ := by
      have hdiag : (∑ p ∈ S ×ˢ S, if p.1 = p.2 then S.card else 0) = S.card ^ 2 := by
        rw [sum_product]
        calc
          _ = ∑ _i ∈ S, S.card := sum_congr rfl fun i hi => by simp [hi]
          _ = _ := by simp [sq]
      rw [sum_add_distrib, hdiag, sum_const, card_product, smul_eq_mul]
      ring

theorem fourth_mono : StrictMono fourth := by
  intro x y h
  exact pow_lt_pow_left₀ (Nat.cast_lt.mpr h) (by positivity) (by decide)

theorem fourth_gap (x k : ℕ) : (k : ℤ) ∣ fourth (x + k) - fourth x := by
  refine ⟨((x : ℤ) + k + x) * (((x : ℤ) + k) ^ 2 + (x : ℤ) ^ 2), ?_⟩
  unfold fourth
  push_cast
  ring

theorem Q_mono (h : ℕ) (hh : 0 < h) : StrictMono (Q h) := by
  intro x y e
  have hd : 0 < (y : ℤ) - x := sub_pos.mpr (Nat.cast_lt.mpr e)
  apply sub_pos.mp
  rw [show Q h y - Q h x = ((y : ℤ) - x) * h *
      (4 * ((x : ℤ)^2 + x*y + (y : ℤ)^2) + 6*h*((x : ℤ)+y) + 4*(h : ℤ)^2) by
    unfold Q fourth
    push_cast
    ring]
  positivity

theorem Q_gap (h x k : ℕ) : (k : ℤ) ∣ Q h (x + k) - Q h x := by
  rw [show Q h (x + k) - Q h x =
      (fourth (x + h + k) - fourth (x + h)) - (fourth (x + k) - fourth x) by
    unfold Q
    rw [add_right_comm x k h]
    ring]
  exact dvd_sub (fourth_gap _ _) (fourth_gap _ _)

/-- The second finite difference is strictly increasing in the base point. -/
theorem Q_convex (h : ℕ) (hh : 0 < h) (k : ℕ) (hk : 0 < k) :
    StrictMono (fun x => Q h (x + k) - Q h x) := by
  intro x y e
  have hd : 0 < (y : ℤ) - x := sub_pos.mpr (Nat.cast_lt.mpr e)
  apply sub_pos.mp
  change 0 < (Q h (y+k) - Q h y) - (Q h (x+k) - Q h x)
  rw [show (Q h (y+k) - Q h y) - (Q h (x+k) - Q h x) =
      12 * (h : ℤ) * k * ((y : ℤ) - x) * ((x : ℤ) + y + h + k) by
    unfold Q fourth
    push_cast
    ring]
  positivity

theorem fourth_fibre (M : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ M)
    (n : ℤ) (hn : n ≠ 0) : fibre S fourth n ≤ maxTau (M ^ 4) := by
  refine fibre_bound S fourth (M ^ 4) fourth_mono fourth_gap Q_mono ?_ n hn
  intro x hx
  rw [Nat.cast_pow]
  exact ⟨by unfold fourth; positivity, fourth_mono.monotone (hs x hx)⟩

theorem Q_fibre (M h : ℕ) (S : Finset ℕ) (hh : 0 < h)
    (hs : ∀ x ∈ S, x + h ≤ M) (n : ℤ) (hn : n ≠ 0) :
    fibre S (Q h) n ≤ maxTau (M ^ 4) := by
  refine fibre_bound S (Q h) (M ^ 4) (Q_mono h hh) (Q_gap h) (Q_convex h hh) ?_ n hn
  intro x hx
  rw [Nat.cast_pow]
  exact ⟨sub_nonneg.mpr (fourth_mono.monotone (Nat.le_add_right x h)),
    (sub_le_self _ (by unfold fourth; positivity : 0 ≤ fourth x)).trans
      (fourth_mono.monotone (hs x hx))⟩

theorem fourth_energy (M : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ M) :
    energy S fourth ≤ (1 + maxTau (M ^ 4)) * S.card ^ 2 :=
  energy_bound S fourth _ fourth_mono (fourth_fibre M S hs)

theorem Q_energy (M h : ℕ) (S : Finset ℕ) (hh : 0 < h)
    (hs : ∀ x ∈ S, x + h ≤ M) :
    energy S (Q h) ≤ (1 + maxTau (M ^ 4)) * S.card ^ 2 :=
  energy_bound S (Q h) _ (Q_mono h hh) (Q_fibre M h S hh hs)

end Quartic.FourthDiff
end


/- File Primitive.lean -/
section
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
end


/- File Rectangle.lean -/
section
/-! From local two-sided bounds to a finite box count, uniform in the centre. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
noncomputable section
namespace Quartic.Rect
open Kernel Grid Expansion

def relation (f : Vec → ℤ) (b : ℕ) : K Vec := fun x y =>
  if (b : ℤ) ∣ f (x-y) then 1 else 0

def major (r : ℕ) : K Vec := fun x y =>
  10*(r:ℝ)*mask r (x.1-y.1) (x.2.1-y.2.1) (x.2.2-y.2.2) + 10/r

def total (b : ℕ) : K Vec := fun x y => (10^b.primeFactors.card / (b:ℝ)) *
  ∑ q ∈ b.divisors, (q:ℝ)^2 * mask q (x.1-y.1) (x.2.1-y.2.1) (x.2.2-y.2.2)

theorem global_bound (f : Vec → ℤ) {b : ℕ} (hb : Squarefree b)
    (hloc : ∀ r ∈ b.primeFactors, Dominates (major r) (relation f r)) :
    Dominates (total b) (relation f b) := by
  have h := Dominates.prod b.primeFactors major (relation f) hloc
  have e : ∏ r ∈ b.primeFactors, major r = total b := by
    funext x y
    simp only [Finset.prod_apply, major, total]
    exact expansion hb _ _ _
  have a : ∏ r ∈ b.primeFactors, relation f r = relation f b := by
    funext x y
    simp only [Finset.prod_apply, relation]
    exact indicator hb _
  rwa [e,a] at h

def inc (p : Index) : Vec := (p.1,p.2.1,p.2.2)
def shift (c : Vec) (p : Index) : Vec := c + inc p

theorem lower (f : Vec → ℤ) (b X Y Z : ℕ) (c : Vec) (S : Finset Vec)
    (hs : ∀ z ∈ S, 2 * (z.1 - c.1).natAbs ≤ X ∧ 2 * (z.2.1 - c.2.1).natAbs ≤ Y ∧
      2 * (z.2.2 - c.2.2).natAbs ≤ Z)
    (hf : ∀ z ∈ S, (b:ℤ) ∣ f z) :
    (X:ℝ)*Y*Z*S.card ≤ 8 * bil (grid X Y Z) (relation f b) (shift c) inc := by
  have h := translated_lower X Y Z c S hs
  let D := grid X Y Z ×ˢ grid X Y Z
  have ht : (D.filter fun p => delta c p ∈ S) ⊆
      D.filter (fun p => (b : ℤ) ∣ f (shift c p.1 - inc p.2)) := by
    intro p hp
    have e : shift c p.1 - inc p.2 = delta c p := by
      simp only [shift, add_sub_assoc, inc, delta]
      rfl
    rw [mem_filter,e]
    exact ⟨(mem_filter.mp hp).1,hf _ (mem_filter.mp hp).2⟩
  have he : ((D.filter (fun p => (b : ℤ) ∣ f (shift c p.1 - inc p.2))).card : ℝ)
      = bil (grid X Y Z) (relation f b) (shift c) inc := by
    simp only [D, card_filter, sum_product, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, bil, relation]
  rw [← he]
  exact_mod_cast h.trans (Nat.mul_le_mul_left 8 (card_le_card ht))

theorem compare (f : Vec → ℤ) {b : ℕ} (hb : Squarefree b)
    (hloc : ∀ r ∈ b.primeFactors, Dominates (major r) (relation f r))
    (X Y Z : ℕ) (c : Vec) :
    bil (grid X Y Z) (relation f b) (shift c) inc ≤
    bil (grid X Y Z) (total b) inc inc := by
  apply (global_bound f hb hloc).translate
  simp only [bil, total, shift, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]

def divCost (b : ℕ) (X Y Z : ℝ) : ℝ :=
  ∑ q ∈ b.divisors, (X+q)*(Y+q)*(Z+q)/((b:ℝ)*q)

theorem upper (b X Y Z : ℕ) (hb : 0 < b) :
    bil (grid X Y Z) (total b) inc inc ≤
      10^b.primeFactors.card * ((X:ℝ)*Y*Z) * divCost b X Y Z := by
  let D := grid X Y Z ×ˢ grid X Y Z
  have h (q : ℕ) :
      (∑ i ∈ grid X Y Z, ∑ j ∈ grid X Y Z, mask q
        ((inc i).1-(inc j).1) ((inc i).2.1-(inc j).2.1) ((inc i).2.2-(inc j).2.2)) =
        ((D.filter (multiple q)).card : ℝ) := by
    simp only [D, card_filter, sum_product, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_zero, Nat.cast_one, inc, multiple, mask]
    rfl
  have es : bil (grid X Y Z) (total b) inc inc =
      10^b.primeFactors.card / (b:ℝ) *
      ∑ q ∈ b.divisors, (q:ℝ)^2 * ((D.filter (multiple q)).card : ℝ) := by
    unfold bil total
    simp only [← Finset.mul_sum]
    congr 1
    simp_rw [sum_comm (s := grid X Y Z) (t := b.divisors)]
    apply sum_congr rfl
    intro q _
    simp only [← Finset.mul_sum, h]
  rw [es, divCost, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' := Nat.pos_of_mem_divisors hq
  have he : (q:ℝ)^3 * (D.filter (multiple q)).card ≤
      (X:ℝ)*Y*Z*(X+q : ℝ)*(Y+q : ℝ)*(Z+q : ℝ) := by
    exact_mod_cast dvd_card_bound X Y Z q
  field_simp
  exact he

theorem count (f : Vec → ℤ) {b : ℕ} (hb : Squarefree b)
    (hloc : ∀ r ∈ b.primeFactors, Dominates (major r) (relation f r))
    {X Y Z : ℕ} (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (c : Vec) (S : Finset Vec)
    (hs : ∀ z ∈ S, 2 * (z.1 - c.1).natAbs ≤ X ∧ 2 * (z.2.1 - c.2.1).natAbs ≤ Y ∧
      2 * (z.2.2 - c.2.2).natAbs ≤ Z)
    (hf : ∀ z ∈ S, (b:ℤ) ∣ f z) :
    (S.card:ℝ) ≤ 8 * 10^b.primeFactors.card * BoxCost.cost b X Y Z := by
  have hp := Nat.pos_of_ne_zero hb.ne_zero
  have h := (compare f hb hloc X Y Z c).trans (upper b X Y Z hp)
  unfold divCost at h
  rw [BoxCost.reindex hp] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (X:ℝ)*Y*Z)
  refine (lower f b X Y Z c S hs hf).trans ?_
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans (le_of_eq (by ring))

end Quartic.Rect
end
end


/- File PlaneCounts.lean -/
section
/-! Projective incidence counts over an actual finite field. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Finset
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace Quartic.PlaneCounts
open Secant

variable {F V : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
abbrev Pt (F V : Type) [Field F] [AddCommGroup V] [Module F V] := ℙ F V
abbrev Ln (F V : Type) [Field F] [AddCommGroup V] [Module F V] := ℙ F (Module.Dual F V)

def incident (l : Ln F V) (p : Pt F V) : Bool := decide (l.rep p.rep = 0)

variable [Fintype (Pt F V)] [Fintype (Ln F V)]

def zeros (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) : Finset (Pt F V) :=
  univ.filter fun p => cubic a B p.rep = 0

omit [Fintype (Pt F V)] in
theorem pencil_size (dim : Module.finrank F V = 3) (p : Pt F V) :
    (univ.filter fun l : Ln F V => incident l p = true).card = Fintype.card F + 1 := by
  simpa only [incident, decide_eq_true_eq] using Pencil.through dim p

omit [Fintype (Pt F V)] in
theorem joint (dim : Module.finrank F V = 3) (p q : Pt F V) (hne : p ≠ q) :
    (univ.filter fun l : Ln F V => incident l p = true ∧ incident l q = true).card = 1 := by
  simpa only [incident, decide_eq_true_eq] using Pencil.two dim p q hne

omit [Fintype (Ln F V)] in
theorem three (dim : Module.finrank F V = 3) (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F))
    (h6 : (6:F) ≠ 0) (ha : ∀ i, a i ≠ 0) (avoid : Good.avoid a)
    (inj : Function.Injective B) (lin : ∀ x, ∑ i, a i^3 * B x i = 0) (l : Ln F V) :
    Flags.weight (zeros a B) incident l ≤ 3 := by
  have o := NoLine.off dim a B h6 ha avoid inj lin l.rep l.rep_ne_zero
  simpa only [Flags.weight, zeros, incident, decide_eq_true_eq, filter_filter]
    using Secant.degree dim a B l.rep l.rep_ne_zero o

variable [DecidableEq V]
omit [Fintype (Pt F V)] in
theorem raw (dim : Module.finrank F V = 3) (w : V) :
    (∑ l : Ln F V, if l.rep w = 0 then (1:ℝ) else 0) =
      (Fintype.card F : ℝ) + 1 + (Fintype.card F : ℝ)^2 * (if w = 0 then 1 else 0) := by
  by_cases hw : w = 0
  · subst w
    simp [Pencil.total dim, Ln]
    ring
  rw [ite_eq_right hw, mul_zero, add_zero]
  let q := Projectivization.mk F w hw
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F w hw
  have e (l : Ln F V) : l.rep w = 0 ↔ incident l q = true := by
    simp [incident,q,← hu,Units.smul_def]
  simp_rw [e]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, pencil_size dim]
  simp

theorem weighted (dim : Module.finrank F V = 3) (a : Fin 4 → F)
    (B : V →ₗ[F] (Fin 4 → F)) (w : V) :
    (∑ l : Ln F V, (Flags.weight (zeros a B) incident l : ℝ) *
      (if l.rep w = 0 then 1 else 0)) =
      ((zeros a B).card : ℝ) + (Fintype.card F : ℝ) *
      ((if cubic a B w = 0 then 1 else 0) +
        (((zeros a B).card : ℝ)-1)*(if w = 0 then 1 else 0)) := by
  classical
  by_cases hw : w = 0
  · subst w
    have hz : cubic a B 0 = 0 := by simp [cubic]
    simp only [hz, map_zero, ite_true, mul_one, ← Nat.cast_sum,
      Flags.flags _ _ (pencil_size dim), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  let q := Projectivization.mk F w hw
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F w hw
  have e (l : Ln F V) : l.rep w = 0 ↔ incident l q = true := by
    simp [incident,q,← hu,Units.smul_def]
  have em : q ∈ zeros a B ↔ cubic a B w = 0 := by
    simp [zeros,q,← hu,Units.smul_def,cubic_smul]
  have hf := congrArg (Nat.cast : ℕ → ℝ)
    (Flags.through (zeros a B) incident (pencil_size dim) (joint dim) q)
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_add, em] at hf
  simp only [e, mul_ite, mul_one, mul_zero, ite_eq_right hw, add_zero]
  rw [hf]

end Quartic.PlaneCounts
end
end


/- File FourierIntegral.lean -/
section
/-! Orthogonality on one real period and exact fourth moments.
All finite sums may have repeated integer frequencies. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace Quartic.FourierIntegral
open Quartic.WeylShift

def circle : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

theorem on_circle {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h : Continuous f) : Integrable f circle := h.integrableOn_Ioc

@[fun_prop]
theorem continuous_phase (x : ℝ) : Continuous (fun a => phase a x) := by
  unfold phase
  fun_prop

theorem integral_phase (n : ℤ) :
    (∫ a, phase a n ∂circle) = if n = 0 then 1 else 0 := by
  unfold circle
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  by_cases hn : n = 0
  · simp [hn, phase]
  rw [ite_eq_right hn]
  let c : ℂ := n * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hn)
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have h (a : ℝ) : phase a n = Complex.exp (c * a) := by
    unfold phase c
    push_cast
    congr 1
    ring
  simp_rw [h]
  rw [integral_exp_mul_complex hc]
  simp [c, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_add (a x y : ℝ) :
    phase a x * phase a y = phase a (x + y) := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

variable {ι : Type*}

theorem expand_sq (a : ℝ) (S : Finset ι) (f : ι → ℤ) (w : ι → ℝ) :
    ((‖∑ x ∈ S, (w x : ℂ) * phase a (f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, ((w x * w y : ℝ) : ℂ) * phase a ((f x - f y : ℤ) : ℝ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, Int.cast_sub, ← phase_diff, Complex.ofReal_mul]
  ring

theorem cross (S : Finset ι) (f : ι → ℤ) (w : ι → ℝ) :
    (∫ a, ‖∑ x ∈ S, (w x : ℂ) * phase a (f x)‖ ^ 2 ∂circle) =
      ∑ x ∈ S, ∑ y ∈ S, if f x = f y then w x * w y else 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [expand_sq]
  rw [integral_finsetSum S (by intros; apply on_circle; fun_prop)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum S (by intros; apply on_circle; fun_prop), Complex.ofReal_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_phase]
  simp only [sub_eq_zero]
  split <;> simp

theorem parseval (A : Finset ℤ) (c : ℤ → ℝ) :
    (∫ a, ‖∑ n ∈ A, (c n : ℂ) * phase a n‖^2 ∂circle) = ∑ n ∈ A, (c n)^2 := by
  rw [cross A (fun n => n) c]
  refine sum_congr rfl fun n hn => ?_
  simp [hn, sq]

theorem square (S : Finset ι) (f : ι → ℤ) :
    (∫ a, ‖∑ x ∈ S, phase a (f x)‖ ^ 2 ∂circle) =
      (((S ×ˢ S).filter fun p => f p.1 = f p.2).card : ℝ) := by
  rw [card_filter, sum_product]
  simpa only [Complex.ofReal_one, one_mul, Nat.cast_sum, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero] using cross S f (fun _ => 1)

theorem fourth (S : Finset ι) (f : ι → ℤ) :
    (∫ a, ‖∑ x ∈ S, phase a (f x)‖ ^ 4 ∂circle) =
      ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun p =>
        f p.1.1 + f p.1.2 = f p.2.1 + f p.2.2).card : ℝ) := by
  rw [← square (S ×ˢ S) (fun p => f p.1 + f p.2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [show 4 = 2 * 2 by rfl, pow_mul, ← norm_pow, sq (∑ x ∈ S, phase a (f x))]
  simp_rw [sum_product, sum_mul, mul_sum, phase_add, Int.cast_add]


theorem expansion (a : ℝ) (S : Finset ι) (f : ι → ℤ) (A : Finset ℤ)
    (ha : ∀ x ∈ S, ∀ y ∈ S, f x - f y ∈ A) :
    ((‖∑ x ∈ S, phase a (f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ A, (((∑ x ∈ S, (S.filter fun y => f x - f y = n).card : ℕ) : ℝ) : ℂ) *
        phase a n := by
  have h := expand_sq a S f (fun _ => 1)
  simp only [one_mul, Complex.ofReal_one] at h
  rw [h]
  simp only [Nat.cast_sum, Complex.ofReal_sum, sum_mul]
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_fiberwise_of_maps_to (ha x hx) (fun y => phase a ((f x - f y : ℤ) : ℝ))]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = ∑ _y ∈ S.filter (fun y => f x - f y = n), phase a n := by
      exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    _ = _ := by simp

theorem fourth_diffs (S : Finset ι) (f : ι → ℤ) (A : Finset ℤ)
    (ha : ∀ x ∈ S, ∀ y ∈ S, f x - f y ∈ A) :
    (∫ a, ‖∑ x ∈ S, phase a (f x)‖ ^ 4 ∂circle) =
      ∑ n ∈ A, ((∑ x ∈ S, (S.filter fun y => f x - f y = n).card : ℕ) : ℝ)^2 := by
  rw [← parseval A (fun n => ((∑ x ∈ S, (S.filter fun y => f x - f y = n).card : ℕ) : ℝ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [← expansion a S f A ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    ← pow_mul]

end Quartic.FourierIntegral
end
end


/- File Interval.lean -/
section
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
end
end


/- File ScaleLaws.lean -/
section
/-! Simultaneous finite parameter bounds for P=n^j and M=P^9.
The explicit product of exceptional-prime factors is dominated by P^153,
so raising the enlarged modulus to j still costs only a fixed power of n. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
open Filter Finset

namespace Quartic.ScaleLaws
open Assembly DivisorGrowth

theorem tau_polynomial (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n^d → (maxTau m : ℝ) ≤ n := by
  filter_upwards [maxTau_pow_le d 1 (by norm_num)] with n hn
  rw [Real.rpow_one] at hn
  intro m hm
  apply le_trans _ hn
  apply Nat.cast_le.mpr
  unfold maxTau
  apply Finset.sup_le_iff.mpr
  intro i hi
  obtain ⟨hp,hq⟩ := mem_Icc.mp hi
  exact maxTau_bound hp (hq.trans hm)

theorem power_two (d : ℕ) : ∀ᶠ n : ℕ in atTop, n^d ≤ 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [h] with n hn
  have hs : (n : ℝ)^d / 2^n < 1 := hn
  rw [div_lt_iff₀ (by positivity), one_mul] at hs
  exact_mod_cast hs.le

theorem sizes (P : ℕ) (hP : 64 ≤ P) :
    let M := P^9
    let T := 64*M*P^3
    let B := 6*(2*P)^4*(4*(2*P)^4)^16
    T ≤ P^13 ∧ (2*P)^4 ≤ P^8 ∧ B*T ≤ P^166 := by
  have hT : 64 * P^9 * P^3 ≤ P^13 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hP)).trans ?_
    rw [← pow_succ', ← pow_add]
  have hq : (2*P)^4 ≤ P^8 := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right P (show 2 ≤ P by omega)) 4).trans ?_
    rw [← sq, ← pow_mul]
  have h1 : 6 * (2*P)^4 ≤ P^9 := by
    exact (Nat.mul_le_mul (show 6 ≤ P by omega) hq).trans_eq (pow_succ' P 8).symm
  have h2 : 4 * (2*P)^4 ≤ P^9 := by
    exact (Nat.mul_le_mul (show 4 ≤ P by omega) hq).trans_eq (pow_succ' P 8).symm
  refine ⟨hT, hq, ?_⟩
  refine (Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 16)) hT).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]

theorem scales (j : ℕ) (hj : 0 < j) :
    ∀ᶠ n : ℕ in atTop,
      let P := n^j
      let M := P^9
      let T := 64*M*P^3
      let B := 6*(2*P)^4*(4*(2*P)^4)^16
      1 ≤ n ∧ T ≤ (n^13)^j ∧ T ≤ 2^n ∧
      (maxTau T : ℝ) ≤ n ∧ (maxTau ((B*T)^j) : ℝ) ≤ n ∧
      (maxTau ((2*P)^4) : ℝ) ≤ n ∧ (maxTau (M^4) : ℝ) ≤ n := by
  filter_upwards [eventually_ge_atTop 64, power_two (j*13), tau_polynomial (j*13),
    tau_polynomial (j*166*j), tau_polynomial (j*8), tau_polynomial (j*9*4)]
    with n hn hpow ht hb hq hm
  have hp : 64 ≤ n^j := hn.trans (Nat.le_self_pow hj.ne' n)
  obtain ⟨hT,hQ,hB⟩ := sizes _ hp
  have hT' := hT.trans_eq (pow_mul n j 13).symm
  refine ⟨by omega, ?_, hT'.trans hpow, ht _ hT', hb _ ?_, hq _ ?_, hm _ ?_⟩
  · rw [← pow_mul n 13 j, Nat.mul_comm 13 j]
    exact hT'
  · rw [pow_mul n (j*166) j, pow_mul n j 166]
    exact Nat.pow_le_pow_left hB _
  · rw [pow_mul n j 8]
    exact hQ
  · rw [pow_mul n (j*9) 4, pow_mul n j 9]

end Quartic.ScaleLaws
end


/- File MixedEnergy.lean -/
section
/-! A common upper bound on four individual additive energies also controls
the mixed energy. No assumption that a function is injective is required. -/

set_option autoImplicit false
open Finset
namespace Quartic.MixedEnergy
open Quartic.FourthDiff

def mixed (S₁ S₂ S₃ S₄ : Finset ℕ) (f₁ f₂ f₃ f₄ : ℕ → ℤ) : ℕ :=
  (((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)).filter fun p =>
    f₁ p.1.1 + f₂ p.1.2 = f₃ p.2.1 + f₄ p.2.2).card

variable {α : Type*}

def pairs (A B : Finset α) (f g : α → ℤ) : ℕ :=
  ((A ×ˢ B).filter fun p => f p.1 = g p.2).card

theorem pairs_eq (A B : Finset α) (f g : α → ℤ) (T : Finset ℤ) (h : A.image f ⊆ T) :
    pairs A B f g = ∑ n ∈ T,
      (A.filter fun x => f x = n).card * (B.filter fun y => g y = n).card := by
  unfold pairs
  rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := T)
    (fun _ hp => h (mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1))]
  refine sum_congr rfl fun n _ => ?_
  rw [← card_product, ← filter_product, filter_filter]
  exact congrArg Finset.card (filter_congr fun p _ => by omega)

/-- Pointwise 2ab ≤ a²+b², summed over the common frequency support. -/
theorem pairs_bound (A B : Finset α) (f g : α → ℤ) (K : ℕ)
    (hf : pairs A A f f ≤ K) (hg : pairs B B g g ≤ K) : pairs A B f g ≤ K := by
  let T := A.image f ∪ B.image g
  have ha : A.image f ⊆ T := subset_union_left
  have hb : B.image g ⊆ T := subset_union_right
  have h : 2 * pairs A B f g ≤ pairs A A f f + pairs B B g g := by
    rw [pairs_eq A B f g T ha, pairs_eq A A f f T ha, pairs_eq B B g g T hb,
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_assoc, ← sq, ← sq]
    exact two_mul_le_add_sq _ _
  omega

/-- Switch from a sum of two functions to their two separate difference counts. -/
theorem reindex (A B : Finset ℕ) (f g : ℕ → ℤ) :
    mixed A B A B f g f g = pairs (A ×ˢ A) (B ×ˢ B)
      (fun p => f p.1 - f p.2) (fun p => g p.1 - g p.2) := by
  unfold mixed pairs
  refine card_nbij' (fun q => ((q.1.1,q.2.1),(q.2.2,q.1.2)))
    (fun q => ((q.1.1,q.2.2),(q.1.2,q.2.1))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro q h
    simp only [mem_coe, mem_filter, mem_product] at h ⊢
    exact ⟨⟨⟨h.1.1.1,h.1.2.1⟩,⟨h.1.2.2,h.1.1.2⟩⟩, by omega⟩
  · intro q h
    simp only [mem_coe, mem_filter, mem_product] at h ⊢
    exact ⟨⟨⟨h.1.1.1,h.1.2.2⟩,⟨h.1.1.2,h.1.2.1⟩⟩, by omega⟩

theorem two_bound (A B : Finset ℕ) (f g : ℕ → ℤ) (K : ℕ)
    (hf : energy A f ≤ K) (hg : energy B g ≤ K) : mixed A B A B f g f g ≤ K := by
  rw [reindex]
  apply pairs_bound
  · rw [← reindex]
    exact hf
  · rw [← reindex]
    exact hg

theorem bound (S₁ S₂ S₃ S₄ : Finset ℕ) (f₁ f₂ f₃ f₄ : ℕ → ℤ) (K : ℕ)
    (h₁ : energy S₁ f₁ ≤ K) (h₂ : energy S₂ f₂ ≤ K)
    (h₃ : energy S₃ f₃ ≤ K) (h₄ : energy S₄ f₄ ≤ K) :
    mixed S₁ S₂ S₃ S₄ f₁ f₂ f₃ f₄ ≤ K :=
  pairs_bound (S₁ ×ˢ S₂) (S₃ ×ˢ S₄) (fun p => f₁ p.1 + f₂ p.2)
    (fun p => f₃ p.1 + f₄ p.2) K
    (two_bound S₁ S₂ f₁ f₂ K h₁ h₂) (two_bound S₃ S₄ f₃ f₄ K h₃ h₄)

theorem energy_mul (S : Finset ℕ) (f : ℕ → ℤ) (c : ℤ) (hc : c ≠ 0) :
    energy S (fun x => c * f x) = energy S f := by
  unfold energy
  refine congrArg Finset.card (filter_congr fun p _ => ?_)
  rw [← mul_add, ← mul_add, mul_right_inj' hc]

theorem energy_neg (S : Finset ℕ) (f : ℕ → ℤ) :
    energy S (fun x => -f x) = energy S f := by
  simpa only [neg_one_mul] using energy_mul S f (-1) (by decide)

end Quartic.MixedEnergy
end


/- File TupleWeight.lean -/
section
/-! The exact number of shifted equal sums attached to each ordered tuple.
Each interval can be empty when the shift is too large. -/
set_option autoImplicit false
open Finset
namespace Quartic.Tuple
open Quartic.FourthDiff

def weight (M : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) (g : ℕ) : ℕ :=
  (((Icc 1 (M-g*p.1.1) ×ˢ Icc 1 (M-g*p.1.2)) ×ˢ
    (Icc 1 (M-g*p.2.1) ×ˢ Icc 1 (M-g*p.2.2))).filter fun x =>
    Q (g*p.1.1) x.1.1 + Q (g*p.1.2) x.1.2 =
    Q (g*p.2.1) x.2.1 + Q (g*p.2.2) x.2.2).card

end Quartic.Tuple
end


/- File LatticeTransport.lean -/
section
/-! Transport a primitive kernel parametrization along a unimodular basis change. -/
set_option autoImplicit false
open scoped Matrix
namespace Quartic.LatticeBase

theorem transport (h : Fin 4 → ℤ) (B : Matrix (Fin 4) (Fin 3) ℤ)
    (N : Matrix (Fin 3) (Fin 4) ℤ) (u : Fin 4 → ℤ)
    (hb : ∀ j, ∑ i, h i * B i j = 0) (hn : N * B = 1)
    (rep : ∀ z : Fin 4 → ℤ, B.mulVec (N.mulVec z) + (∑ i, h i * z i) • u = z)
    (kill : N.mulVec u = 0) (U V : Matrix (Fin 3) (Fin 3) ℤ)
    (hu : U * V = 1) (hv : V * U = 1) :
    (∀ j, ∑ i, h i * (B*U) i j = 0) ∧ (V*N) * (B*U) = 1 ∧
      (∀ z : Fin 4 → ℤ, (B*U).mulVec ((V*N).mulVec z) + (∑ i, h i * z i) • u = z) ∧
      (V*N).mulVec u = 0 := by
  have h₀ : h ᵥ* B = 0 := funext hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have h₁ : h ᵥ* (B*U) = 0 := by rw [← Matrix.vecMul_vecMul, h₀, Matrix.zero_vecMul]
    exact congrFun h₁ j
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc N B U, hn, Matrix.one_mul,
      hv]
  · intro z
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc U V N, hu, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, rep]
  · rw [← Matrix.mulVec_mulVec, kill, Matrix.mulVec_zero]

/-- Integral kernel coordinates with the correct Gram determinant and a
controlled product of column norms. -/
theorem exists_reduced (h : Fin 4 → ℤ)
    (primitive : ∃ u : Fin 4 → ℤ, ∑ i, h i * u i = 1) :
    ∃ (B : Matrix (Fin 4) (Fin 3) ℤ) (N : Matrix (Fin 3) (Fin 4) ℤ) (u : Fin 4 → ℤ),
      (∑ i, h i * u i = 1) ∧ (∀ j, ∑ i, h i * B i j = 0) ∧ N * B = 1 ∧
      (∀ z : Fin 4 → ℤ, B.mulVec (N.mulVec z) + (∑ i, h i * z i) • u = z) ∧
      N.mulVec u = 0 ∧ (Bᵀ * B).det = ∑ i, (h i)^2 ∧
      (∏ j, ∑ i, (B i j)^2) ≤ 8 * (Bᵀ * B).det := by
  obtain ⟨B,N,u,hu,hb,hn,_,rep,kill⟩ := exists_basis h primitive
  have hd := LatticeDet.gram_det h B N u hu hb hn
  have hp : 0 < (Bᵀ * B).det := by
    rw [hd]
    have hs (i : Fin 4) (_ : i ∈ Finset.univ) : 0 ≤ (h i)^2 := sq_nonneg _
    refine lt_of_le_of_ne (Finset.sum_nonneg hs) ?_
    intro he
    have hz (i : Fin 4) : h i = 0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonneg hs).mp he.symm i (Finset.mem_univ i)
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hh
    simp [hz] at hu
  obtain ⟨U, V, hUV, hVU, prod⟩ := LatticeReduce.reduce B hp
  obtain ⟨hb',hn',rep',kill'⟩ := transport h B N u hb hn rep kill U V hUV hVU
  have hd' := LatticeDet.gram_det h _ _ u hu hb' hn'
  refine ⟨B*U,V*N,u,hu,hb',hn',rep',kill',hd',?_⟩
  rw [hd', ← hd]
  exact prod

/-- Sharp uniform scale for the squared covolume in a dyadic prime box. -/
theorem scale (a : Fin 4 → ℤ) (P : ℕ) (hP : 1 ≤ P)
    (hlo : ∀ i, P ≤ (a i).natAbs) (hhi : ∀ i, (a i).natAbs ≤ 2*P) :
    (P:ℤ)^6 ≤ ∑ i, ((a i)^3)^2 ∧ ∑ i, ((a i)^3)^2 ≤ 256*(P:ℤ)^6 := by
  have h₀ : 0 ≤ (P : ℤ) := by exact_mod_cast (Nat.zero_le 1).trans hP
  have he (i : Fin 4) : ((a i)^3)^2 = ((a i).natAbs : ℤ)^6 := by
    rw [← Int.natAbs_pow_two, Int.natAbs_pow, Nat.cast_pow, ← pow_mul]
  simp_rw [he]
  constructor
  · have h : (P:ℤ) ≤ (a 0).natAbs := by exact_mod_cast hlo 0
    refine (pow_le_pow_left₀ h₀ h 6).trans ?_
    exact Finset.single_le_sum (f := fun i => ((a i).natAbs : ℤ)^6)
      (fun _ _ => pow_nonneg (Int.natCast_nonneg _) _) (Finset.mem_univ _)
  · calc
      _ ≤ ∑ _i : Fin 4, (2*(P:ℤ))^6 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (Int.natCast_nonneg _) (by exact_mod_cast hhi i) 6
      _ = 256 * (P:ℤ)^6 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The reduced integral basis for the original nonexceptional signed
prime tuple. No chosen basis, Bézout vector, rank or covolume hypothesis. -/
theorem prime_reduced (a : Fin 4 → ℤ) (P : ℕ) (hP : 1 ≤ P)
    (ha : ∀ i, (a i).natAbs.Prime) (hlo : ∀ i, P ≤ (a i).natAbs)
    (hhi : ∀ i, (a i).natAbs ≤ 2*P) (hs : ∀ s : Fin 4 → Bool, Good.signed a s ≠ 0) :
    ∃ (B : Matrix (Fin 4) (Fin 3) ℤ) (N : Matrix (Fin 3) (Fin 4) ℤ) (u : Fin 4 → ℤ),
      (∀ j, ∑ i, (a i)^3 * B i j = 0) ∧ N*B = 1 ∧
      (∀ z : Fin 4 → ℤ, B.mulVec (N.mulVec z) + (∑ i, (a i)^3 * z i) • u = z) ∧
      (P:ℤ)^6 ≤ (Bᵀ*B).det ∧ (Bᵀ*B).det ≤ 256*(P:ℤ)^6 ∧
      (∏ j, ∑ i, (B i j)^2) ≤ 8 * (Bᵀ*B).det := by
  obtain ⟨B,N,u,_,hb,hn,rep,_,hd,prod⟩ :=
    exists_reduced (fun i => (a i)^3) (Primitive.primitive a ha hs)
  obtain ⟨low, high⟩ := scale a P hP hlo hhi
  exact ⟨B,N,u,hb,hn,rep,low.trans_eq hd.symm,hd.trans_le high,prod⟩

end Quartic.LatticeBase
end


/- File Proposition.lean -/
section
/-! A finite form of the cubic count. The remaining assumptions are projective
incidence data and a lattice chart. There is no estimate on a translated box,
a Fourier transform, a divisor fibre or the number of solutions among them. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset
noncomputable section
namespace Quartic.Cubic
open Grid Rect Kernel Layer Assembly

/-- Ordinary (uncentred) counts in a projective plane. Line labels are
natural numbers. Coordinates on the residue field can be encoded by Fin r. -/
structure PlaneData (f : Vec → ℤ) (r : ℕ) where
  reduce : Vec → (Fin r × Fin r × Fin r)
  reduction : ∀ x y, eqK reduce x y = Expansion.mask r
    (x.1-y.1) (x.2.1-y.2.1) (x.2.2-y.2.2)
  lines : Finset ℕ
  form : ℕ → Vec → Fin r
  points : ℕ
  onLine : ℕ → ℕ
  size : lines.card = r^2 + r + 1
  cap : points ≤ 6*r
  degree : ∀ i ∈ lines, onLine i ≤ 3
  flags : ∑ i ∈ lines, onLine i = points*(r+1)
  pencil : ∀ x y, ∑ i ∈ lines, eqK (form i) x y =
    (r:ℝ)+1 + (r:ℝ)^2 * eqK reduce x y
  through : ∀ x y, ∑ i ∈ lines, (onLine i:ℝ) * eqK (form i) x y =
    (points:ℝ) + r * (relation f r x y + ((points:ℝ)-1)*eqK reduce x y)

theorem from_plane {f : Vec → ℤ} {r : ℕ} (hr : 1 ≤ r) (W : PlaneData f r) :
    Dominates (major r) (relation f r) := by
  have size : (W.lines.card:ℝ) = (r:ℝ)^2 + r + 1 := by exact_mod_cast W.size
  have hf : ∑ i ∈ W.lines, (W.onLine i:ℝ) = (W.points:ℝ)*(r+1) := by
    exact_mod_cast W.flags
  have h : major r = fun x y => 10*(r:ℝ)*eqK W.reduce x y + 10/r := by
    funext x y
    rw [major, W.reduction]
  rw [h]
  apply localGram (relation f r) W.reduce W.lines W.form (fun i => (W.onLine i:ℝ))
    (U := W.points) (by exact_mod_cast hr) (by simp) (by positivity) (by exact_mod_cast W.cap)
  · intro i hi
    exact ⟨by positivity, by exact_mod_cast W.degree i hi⟩
  · intro x y
    simp only [plane, sum_sub_distrib, ← mul_sum, W.pencil, sum_const, nsmul_eq_mul, size]
    ring
  · intro x y
    have he (i : ℕ) : (W.onLine i:ℝ) * plane (r:ℝ) (W.form i) x y =
        r * ((W.onLine i:ℝ) * eqK (W.form i) x y) - W.onLine i := by
      unfold plane
      ring
    simp only [he, sum_sub_distrib, ← mul_sum, W.through, hf]
    ring

variable {α : Type*}

/-- Chart data obtained on paper from the basis of the kernel of L. -/
structure Chart (A : Finset α) (C L : α → ℤ) (f : Vec → ℤ) (X Y Z : ℕ) where
  coord : α → Vec
  center : ℤ → Vec
  unique : ∀ a ∈ A, ∀ b ∈ A, L a = L b → coord a = coord b → a = b
  reduce : ∀ a ∈ A, L a ∣ C a - f (coord a)
  size : ∀ a ∈ A, 2*((coord a).1 - (center (L a)).1).natAbs ≤ X ∧
    2*((coord a).2.1 - (center (L a)).2.1).natAbs ≤ Y ∧
    2*((coord a).2.2 - (center (L a)).2.2).natAbs ≤ Z

theorem level_estimate {A : Finset α} {C L : α → ℤ} {f : Vec → ℤ} {X Y Z : ℕ}
    (chart : Chart A C L f X Y Z) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    {T b : ℕ} (hb : Squarefree b) (hT : b ≤ T)
    (geo : ∀ r ∈ b.primeFactors, Nonempty (PlaneData f r))
    (t : ℤ) (ht : (b:ℤ) ∣ t) :
    (level A C L t b : ℝ) ≤ (8*(maxTau T : ℝ)^4)*BoxCost.cost b X Y Z := by
  classical
  let S := A.filter fun a => L a = t ∧ (b:ℤ) ∣ C a
  have hc : level A C L t b = (S.image chart.coord).card := by
    symm
    apply card_image_of_injOn
    intro a ha d hd he
    obtain ⟨ha',hta,_⟩ := mem_filter.mp ha
    obtain ⟨hd',htd,_⟩ := mem_filter.mp hd
    exact chart.unique a ha' d hd' (hta.trans htd.symm) he
  have hl (r : ℕ) (hr : r ∈ b.primeFactors) : Dominates (major r) (relation f r) :=
    from_plane (Nat.prime_of_mem_primeFactors hr).pos (geo r hr).some
  have h₁ := Nat.pos_of_ne_zero hb.ne_zero
  rw [hc]
  refine (Rect.count f hb hl hx hy hz (chart.center t) _ ?_ ?_).trans ?_
  · intro z hz'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz'
    obtain ⟨ha',hta,_⟩ := mem_filter.mp ha
    simpa only [hta] using chart.size a ha'
  · intro z hz'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz'
    obtain ⟨ha',hta,hd⟩ := mem_filter.mp ha
    have e : (b:ℤ) ∣ L a := hta.symm ▸ ht
    have g := dvd_sub hd (e.trans (chart.reduce a ha'))
    simpa using g
  · have hp : 0 ≤ BoxCost.cost b X Y Z := by
      unfold BoxCost.cost
      positivity
    have htau : (b.divisors.card:ℝ) ≤ maxTau T := by exact_mod_cast maxTau_bound h₁ hT
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Expansion.tenBound hb).trans (pow_le_pow_left₀ (by positivity) htau 4)) (by norm_num)) hp

/-- The finite bound for all actual ordered pairs, including every zero level shift.
R is an auxiliary j-th root bound, not the shift cutoff of the original paper. -/
theorem proposition_three (A : Finset α) (G : Finset ℕ) (C L : α → ℤ) (f : Vec → ℤ)
    {T E R j k X Y Z : ℕ}
    (hg : G.card ≤ T) (hl : ∀ z ∈ A, (L z).natAbs ≤ T)
    (he : E ≠ 0) (hj : 0 < j) (hr : T ≤ R^j) (hk : T ≤ 2^k)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hX : X ≤ T) (hY : Y ≤ T) (hZ : Z ≤ T)
    (chart : Chart A C L f X Y Z)
    (geo : ∀ r : ℕ, r.Prime → ¬ r ∣ E → r ≤ T → Nonempty (PlaneData f r)) :
    (((A ×ˢ G).filter fun q => C q.1 + (q.2 : ℤ)^2 * L q.1 = 0).card : ℝ) ≤
    3 * (8*(maxTau T:ℝ)^4) * ((maxTau T:ℝ) *
      (4 * ((X:ℝ)*Y*Z) * ((maxTau ((E*T)^j):ℝ) * ((R : ℝ)+1)) * (k+1)
        + 4 * (T : ℝ)^2)) := by
  apply assemble A G C L hg hl he hj hr hk (by exact_mod_cast hx)
    (by exact_mod_cast hy) (by exact_mod_cast hz) (by exact_mod_cast hX)
    (by exact_mod_cast hY) (by exact_mod_cast hZ) (by positivity)
  intro n hn t ht
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  obtain ⟨d,sq,_,e⟩ := goodRad_spec n E
  have bT := (goodRad_bounds hn₁ E).2.trans hn₂
  apply level_estimate chart hx hy hz sq bT
  · intro r h
    rw [e] at h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact geo r (Nat.prime_of_mem_primeFactors h₁) h₂
      ((Nat.le_of_dvd hn₁ (Nat.dvd_of_mem_primeFactors h₁)).trans hn₂)
  · have hd : (goodRad n E : ℤ) ∣ (n:ℤ) := by exact_mod_cast d
    rcases ht with rfl | rfl | rfl
    · exact hd
    · exact dvd_neg.mpr hd
    · exact dvd_zero _

end Quartic.Cubic
end
end


/- File MomentDef.lean -/
section
/-! Ordinary unweighted eighth moment on (0,1]. -/
set_option autoImplicit false
open MeasureTheory
namespace Quartic.Lift

noncomputable def I8 (M : ℕ) : ℝ :=
  ∫ a, ‖WeylShift.F M a‖^8 ∂FourierIntegral.circle

end Quartic.Lift
end


/- File ShiftIntegral.lean -/
section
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
end
end


/- File UniformScale.lean -/
section
/-! A single threshold for all admissible M and P. Only the majorizing
scale n tends to infinity. Neither P nor M needs a prescribed growth rate. -/
set_option autoImplicit false
open Filter

namespace Quartic.ScaleLaws
open Assembly

theorem uniform (d : ℕ) (hd : 0 < d) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n M P : ℕ, N ≤ n → 1 ≤ P → P^3 ≤ M → M ≤ n^d →
      let T := 64*M*P^3
      let B := 6*(2*P)^4*(4*(2*P)^4)^16
      T ≤ (n^3)^d ∧ T ≤ 2^n ∧ (maxTau T : ℝ) ≤ n ∧
        (maxTau ((B*T)^d) : ℝ) ≤ n := by
  have hall := (eventually_ge_atTop (64 : ℕ)).and
    ((power_two (d*3)).and ((tau_polynomial (d*3)).and (tau_polynomial (d*166*d))))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  intro n M P hn _ hp hm
  obtain ⟨hn64,hpow,ht,hb⟩ := hN n ((le_max_right _ _).trans hn)
  have hs : 64 ≤ n^d := hn64.trans (Nat.le_self_pow hd.ne' n)
  have hp3 : P^3 ≤ n^d := hp.trans hm
  have hp1 : P ≤ n^d := (Nat.le_self_pow (by decide : 3 ≠ 0) P).trans hp3
  have hT : 64*M*P^3 ≤ n^(d*3) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hs hm) hp3).trans ?_
    rw [pow_mul n d 3, pow_succ, sq]
  have hB : 6*(2*P)^4*(4*(2*P)^4)^16 * (64*M*P^3) ≤ (n^d)^166 := by
    have hq : (2*P)^4 ≤ (2*n^d)^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hp1) _
    have hM : M ≤ (n^d)^9 := hm.trans (Nat.le_self_pow (by decide : 9 ≠ 0) _)
    refine le_trans ?_ (sizes (n^d) hs).2.2
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hq)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hq) 16))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hM) (Nat.pow_le_pow_left hp1 3))
  refine ⟨?_, hT.trans hpow, ht _ hT, hb _ ?_⟩
  · rw [← pow_mul n 3 d, Nat.mul_comm 3 d]
    exact hT
  · rw [pow_mul n (d*166) d, pow_mul n d 166]
    exact Nat.pow_le_pow_left hB _

end Quartic.ScaleLaws
end


/- File Exceptional.lean -/
section
/-! Exceptional signed tuples by mixed fourth-power energy. -/
set_option autoImplicit false
open Finset
namespace Quartic.Tuple
open Quartic.FourthDiff Quartic.MixedEnergy

private def signedFourth (b : Bool) (x : ℕ) : ℤ :=
  if b then fourth x else -(fourth x)

private theorem signs (p : (ℕ × ℕ) × (ℕ × ℕ)) (s : Fin 4 → Bool) :
    Good.signed (coeff p) s = 0 →
      signedFourth (s 0) p.1.1 + signedFourth (s 1) p.1.2 =
        -signedFourth (s 2) p.2.1 + -signedFourth (s 3) p.2.2 := by
  unfold Good.signed
  rw [Fin.sum_univ_four]
  have hn (z : ℤ) : (-z)^4 = z^4 := by ring
  simp only [signedFourth, fourth, show coeff p 0 = (p.1.1 : ℤ) from rfl,
    show coeff p 1 = (p.1.2 : ℤ) from rfl, show coeff p 2 = -(p.2.1 : ℤ) from rfl,
    show coeff p 3 = -(p.2.2 : ℤ) from rfl, hn]
  intro h
  linarith only [h]

/-- Any of the sixteen signed sums may vanish. No primality condition
is needed for the exceptional-tuple count. -/
theorem exceptional (S : Finset ℕ) (P : ℕ) (hs : ∀ p ∈ S, p ≤ 2*P) :
    (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
      (fun p => ∃ s : Fin 4 → Bool, Good.signed (coeff p) s = 0)).card ≤
    16*((1+Assembly.maxTau ((2*P)^4))*S.card^2) := by
  let B := (S ×ˢ S) ×ˢ (S ×ˢ S)
  let C := fun s : Fin 4 → Bool => B.filter fun p => Good.signed (coeff p) s = 0
  let K := (1+Assembly.maxTau ((2*P)^4))*S.card^2
  have h (b : Bool) : energy S (signedFourth b) ≤ K := by
    cases b
    · change energy S (fun x => -fourth x) ≤ K
      rw [energy_neg]
      exact fourth_energy (2*P) S hs
    · exact fourth_energy (2*P) S hs
  have hh (b : Bool) : energy S (fun x => -signedFourth b x) ≤ K := by
    rw [energy_neg]; exact h b
  have one (s : Fin 4 → Bool) : (C s).card ≤ K := by
    refine le_trans ?_ (bound S S S S _ _ _ _ K (h (s 0)) (h (s 1)) (hh (s 2)) (hh (s 3)))
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, signs p s (mem_filter.mp hp).2⟩
  calc
    _ ≤ (univ.biUnion C).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hb,s,hs'⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨s, mem_univ _, mem_filter.mpr ⟨hb,hs'⟩⟩
    _ ≤ ∑ s, (C s).card := card_biUnion_le
    _ ≤ ∑ _s : Fin 4 → Bool, K := sum_le_sum fun s _ => one s
    _ = 16*K := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.nsmul_eq_mul]
      rfl

end Quartic.Tuple
end


/- File Chart.lean -/
section
/-! Concrete cubic and linear forms in the original four variables.
Only the representation by integral lattice coordinates and control of
their widths are needed for the chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset
namespace Quartic.Four
open Grid Cubic Assembly

abbrev Vec4 := Fin 4 → ℤ

def C (a z : Vec4) : ℤ := ∑ i, a i * (z i)^3
def L (a z : Vec4) : ℤ := ∑ i, (a i)^3 * z i

/-- Restriction of the cubic to the image of the coordinate map. -/
def restricted (a : Vec4) (B : Vec → Vec4) (x : Vec) : ℤ := C a (B x)

/-- Congruence from the exact integral decomposition, valid also at t=0. -/
theorem reduction (a z u y : Vec4) (t : ℤ)
    (h : ∀ i, z i = t * u i + y i) : t ∣ C a z - C a y := by
  unfold C
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  refine ⟨a i * u i * ((t*u i)^2 + 3*t*u i*y i + 3*(y i)^2), ?_⟩
  rw [h i]
  ring

theorem linear_bound {H D : ℕ} {a z : Vec4}
    (ha : ∀ i, (a i).natAbs ≤ H) (hz : ∀ i, (z i).natAbs ≤ D) :
    (L a z).natAbs ≤ 4 * H^3 * D := by
  unfold L
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 4, H^3 * D := by
      apply sum_le_sum
      intro i _
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (ha i) _) (hz i)
    _ = _ := by simp [mul_assoc]

theorem prime_scale {P M : ℕ} {a z : Vec4}
    (ha : ∀ i, (a i).natAbs ≤ 2*P) (hz : ∀ i, (z i).natAbs ≤ 2*M) :
    (L a z).natAbs ≤ 64*M*P^3 := by
  refine (linear_bound ha hz).trans_eq ?_
  ring

/-- Only coordinate widths and a reconstruction identity are required.
For a kernel basis B and L(u)=1 the identity reads z=L(z)u+B(coord z). -/
def chart {A : Finset Vec4} {a u : Vec4} {B : Vec → Vec4}
    {coord : Vec4 → Vec} {center : ℤ → Vec} {X Y Z : ℕ}
    (rep : ∀ z ∈ A, ∀ i, z i = L a z * u i + B (coord z) i)
    (width : ∀ z ∈ A, 2*((coord z).1 - (center (L a z)).1).natAbs ≤ X ∧
      2*((coord z).2.1 - (center (L a z)).2.1).natAbs ≤ Y ∧
      2*((coord z).2.2 - (center (L a z)).2.2).natAbs ≤ Z) :
    Chart A (C a) (L a) (restricted a B) X Y Z where
  coord := coord
  center := center
  unique := by
    intro z hz w hw hL hx
    funext i
    rw [rep z hz i, rep w hw i, hL, hx]
  reduce := fun z hz => reduction a z u (B (coord z)) (L a z) (rep z hz)
  size := width

/-- Four-variable specialization. The absolute values of the signed prime
coefficients and of the original positions are at most 2P and 2M. -/
theorem count_four (A : Finset Vec4) (G : Finset ℕ) (a u : Vec4) (B : Vec → Vec4)
    (coord : Vec4 → Vec) (center : ℤ → Vec) {M P T E R j k X Y Z : ℕ}
    (ha : ∀ i, (a i).natAbs ≤ 2*P) (hz' : ∀ z ∈ A, ∀ i, (z i).natAbs ≤ 2*M)
    (hT : 64*M*P^3 ≤ T) (hg : G.card ≤ T)
    (he : E ≠ 0) (hj : 0 < j) (hr : T ≤ R^j) (hk : T ≤ 2^k)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hX : X ≤ T) (hY : Y ≤ T) (hZ : Z ≤ T)
    (rep : ∀ z ∈ A, ∀ i, z i = L a z * u i + B (coord z) i)
    (width : ∀ z ∈ A, 2*((coord z).1 - (center (L a z)).1).natAbs ≤ X ∧
      2*((coord z).2.1 - (center (L a z)).2.1).natAbs ≤ Y ∧
      2*((coord z).2.2 - (center (L a z)).2.2).natAbs ≤ Z)
    (geo : ∀ r : ℕ, r.Prime → ¬ r ∣ E → r ≤ T → Nonempty (PlaneData (restricted a B) r)) :
    (((A ×ˢ G).filter fun q => C a q.1 + (q.2 : ℤ)^2 * L a q.1 = 0).card : ℝ) ≤
    3 * (8*(maxTau T:ℝ)^4) * ((maxTau T:ℝ) *
      (4 * ((X:ℝ)*Y*Z) * ((maxTau ((E*T)^j):ℝ) * ((R : ℝ)+1)) * (k+1)
        + 4 * (T : ℝ)^2)) :=
  proposition_three A G (C a) (L a) (restricted a B) hg
    (fun z hz₀ => (prime_scale ha (hz' z hz₀)).trans hT)
    he hj hr hk hx hy hz hX hY hZ (chart rep width) geo

end Quartic.Four
end


/- File MomentLift.lean -/
section
/-! Transfer from the sparse family of integer powers to every interval.
Monotonicity here comes from exact orthogonality after integrating.
Pointwise monotonicity of the absolute value of a Weyl sum is not needed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Finset Filter
namespace Quartic.Lift
open FourierIntegral WeylShift

def pairs (M : ℕ) : Finset (ℕ × ℕ) := Icc 1 M ×ˢ Icc 1 M

def pairFreq (p : ℕ × ℕ) : ℤ := (p.1 : ℤ)^4 + (p.2 : ℤ)^4

/-- The fourth moment of the paired exponential sum is exactly I8. -/
theorem eighth (M : ℕ) :
    I8 M = (((((pairs M ×ˢ pairs M) ×ˢ (pairs M ×ˢ pairs M)).filter fun p =>
      pairFreq p.1.1 + pairFreq p.1.2 = pairFreq p.2.1 + pairFreq p.2.2).card) : ℝ) := by
  rw [← FourierIntegral.fourth (pairs M) pairFreq]
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  change ‖F M a‖^8 = ‖∑ p ∈ pairs M, phase a (pairFreq p)‖^4
  rw [show 8 = 2 * 4 by rfl, pow_mul, ← norm_pow, sq (F M a)]
  unfold F pairs pairFreq
  simp_rw [sum_product, sum_mul, mul_sum, phase_add, Int.cast_add, Int.cast_pow,
    Int.cast_natCast]

theorem monotone_I8 : Monotone I8 := by
  intro M N h
  have hi : Icc 1 M ⊆ Icc 1 N := fun _ hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans h⟩
  have hp : pairs M ⊆ pairs N := product_subset_product hi hi
  have hq := product_subset_product hp hp
  rw [eighth, eighth]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product hq hq)))

/-- A monotone function bounded on large d-th powers admits a bound on
every positive integer. Adding N to the rounded root covers small M too. -/
theorem power_lift {f : ℕ → ℝ} (hf : Monotone f) {d b : ℕ} (hd : 0 < d)
    (h : ∀ᶠ n : ℕ in atTop, f (n^d) ≤ (n:ℝ)^b) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → f M ≤ C * (M:ℝ)^((b:ℝ)/d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨((N:ℝ)+2)^b, by positivity, ?_⟩
  intro M hM
  let x := (M:ℝ)^((d:ℝ)⁻¹)
  let n := N + ⌈x⌉₊
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hx : 1 ≤ x := Real.one_le_rpow hm (by positivity)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hn : N ≤ n := Nat.le_add_right _ _
  have hx₁ : x ≤ (n:ℝ) := (Nat.le_ceil x).trans
    (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hmd : M ≤ n^d := by
    have e : x^d = (M:ℝ) := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
    have le : (M:ℝ) ≤ (n:ℝ)^d := e.symm.trans_le (pow_le_pow_left₀ hx₀ hx₁ _)
    exact_mod_cast le
  have hn' : (n:ℝ) ≤ ((N:ℝ)+2)*x := by
    unfold n
    rw [Nat.cast_add]
    have hnx := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) hx
    linarith only [hnx, hx, Nat.ceil_lt_add_one hx₀]
  calc
    f M ≤ f (n^d) := hf hmd
    _ ≤ (n:ℝ)^b := hN n hn
    _ ≤ (((N:ℝ)+2)*x)^b := pow_le_pow_left₀ (by positivity) hn' _
    _ = _ := by
      rw [mul_pow, div_eq_mul_inv, mul_comm (b:ℝ), Real.rpow_mul_natCast (by positivity)]

/-- One may choose different thresholds for each j. The final constant
is independent of M and absorbs all small positive intervals. -/
theorem all_M (h : ∀ j : ℕ, 0 < j → ∀ᶠ n : ℕ in atTop,
    I8 (n^(9*j)) ≤ (n:ℝ)^(44*j+100)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      I8 M ≤ C * (M:ℝ)^((44:ℝ)/9+ε) := by
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt ((100:ℝ)/(9*ε))
  have hj₀ : 0 < j := by
    exact_mod_cast lt_trans (by positivity : (0:ℝ) < 100/(9*ε)) hj
  have he : ((44*j+100:ℕ):ℝ) / ((9*j:ℕ):ℝ) ≤ (44:ℝ)/9+ε := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [(div_lt_iff₀ (by positivity : (0:ℝ) < 9*ε)).mp hj]
  obtain ⟨C,hC,hb⟩ := power_lift monotone_I8 (d := 9*j) (b := 44*j+100)
    (by positivity) (h j hj₀)
  refine ⟨C,hC,?_⟩
  intro M hM
  exact (hb _ hM).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) he) hC.le)

end Quartic.Lift
end
end


/- File EquationFour.lean -/
section
/-! Full-interval reduction with explicit losses. The two costs keep
the harmonic sum W and the largest divisor count T visible. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
namespace Quartic.FourierIntegral
open Quartic.WeylShift Quartic.Assembly Quartic.ShiftSupport

theorem tauCap_eq (M : ℕ) : tauCap M = maxTau (M^4) := by
  unfold tauCap maxTau
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun n hn => ?_
    by_cases h : n = 0
    · simp [h]
    exact maxTau_bound (Nat.pos_of_ne_zero h) (Nat.lt_succ_iff.mp (mem_range.mp hn))
  · refine Finset.sup_le_iff.mpr fun n hn => ?_
    exact le_sup (f := fun n : ℕ => n.divisors.card)
      (mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2))

theorem F_fourth (M : ℕ) :
    (∫ a, ‖F M a‖ ^ 4 ∂circle) ≤ (1+(maxTau (M^4):ℝ))*(M:ℝ)^2 := by
  have hc := FourthDiff.fourth_energy M (Icc 1 M) (fun x hx => (mem_Icc.mp hx).2)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have he : (∫ a, ‖F M a‖ ^ 4 ∂circle) =
      (FourthDiff.energy (Icc 1 M) FourthDiff.fourth : ℝ) := by
    simpa only [F, FourthDiff.energy, FourthDiff.fourth, Int.cast_pow, Int.cast_natCast]
      using fourth (Icc 1 M) FourthDiff.fourth
  rw [he]
  exact_mod_cast hc

/-- The finite form of (4), including the real integral, centering and
the fourth moment of F. No assumption about the number of primes is used. -/
theorem equation_four {M L : ℕ} {P : Finset ℕ} {W : ℝ}
    (hL : 0 < L) (hP : P ⊆ Icc L (2 * L))
    (hW : W = ∑ p ∈ P, (1 : ℝ) / p) (hpos : 0 < W) (hML : L^9 ≤ M) :
    (∫ a, ‖F M a‖ ^ 8 ∂circle) ≤
      2*(32/W^2)*(1+(maxTau (M^4):ℝ))*(1+2*(maxTau (M^4):ℝ))*((M/L:ℕ):ℝ)*(M:ℝ)^4 +
      (32/W^2)^2*(maxTau (M^4):ℝ)*((M/L:ℕ):ℝ)^2*H M L P := by
  have hR : L^2 ≤ M/L := by
    rw [Nat.le_div_iff_mul_le hL, ← pow_succ]
    exact (Nat.pow_le_pow_right hL (by decide : 3 ≤ 9)).trans hML
  simpa only [tauCap_eq] using actual_four hL hP hW hpos hR (F_fourth M)

/-- Cauchy–Schwarz for the genuine sixth moment on the same period. -/
theorem sixth_sq (M : ℕ) :
    (∫ a, ‖F M a‖ ^ 6 ∂circle)^2 ≤
      (∫ a, ‖F M a‖ ^ 4 ∂circle) * (∫ a, ‖F M a‖ ^ 8 ∂circle) := by
  have hm (k : ℕ) : MemLp (fun a => ‖F M a‖ ^ k) (ENNReal.ofReal 2) circle := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq (F_integrable M k).aestronglyMeasurable).mpr
      (on_circle (by fun_prop))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x => by dsimp; positivity))
    (Filter.Eventually.of_forall (fun x => by dsimp; positivity)) (hm 2) (hm 4)
  simp only [Real.rpow_two, ← pow_add, ← pow_mul, ← Real.sqrt_eq_rpow] at h
  have hn (k : ℕ) : 0 ≤ (∫ a, ‖F M a‖ ^ k ∂circle) :=
    integral_nonneg (fun _ => by positivity)
  have hs := pow_le_pow_left₀ (hn 6) h 2
  rw [mul_pow, Real.sq_sqrt (hn 4), Real.sq_sqrt (hn 8)] at hs
  exact hs

end Quartic.FourierIntegral
end
end


/- File TupleCount.lean -/
section
/-! Orthogonality followed by an exact regrouping of the ordered labelled
solutions, retaining the four shift labels and their multiplicities. -/
set_option autoImplicit false
open Finset
namespace Quartic.Tuple
open Quartic.FourthDiff Quartic.ShiftSupport Quartic.FourierIntegral

abbrev FourLabels (α : Type) := (α × α) × (α × α)

theorem mem_term (M g : ℕ) (S : Finset ℕ) (u : ℕ × ℕ) :
    u ∈ terms M g S ↔ u.1 ∈ S ∧ u.2 ∈ Icc 1 (M - g * u.1) := by
  simp only [terms, mem_filter, mem_product, mem_range, mem_Icc]
  constructor
  · rintro ⟨⟨hp,_⟩,hx,hh⟩
    exact ⟨hp,hx,by omega⟩
  · rintro ⟨hp,hx,hh⟩
    exact ⟨⟨hp,by omega⟩,hx,by omega⟩

theorem freq_Q (g : ℕ) (u : ℕ × ℕ) : freq g u = Q (g * u.1) u.2 := by
  simp [freq, Q, FourthDiff.fourth]

def labelled (M g : ℕ) (S : Finset ℕ) : Finset (FourLabels (ℕ × ℕ)) :=
  ((terms M g S ×ˢ terms M g S) ×ˢ (terms M g S ×ˢ terms M g S)).filter fun p =>
    freq g p.1.1 + freq g p.1.2 = freq g p.2.1 + freq g p.2.2

def starts (M g : ℕ) (p : FourLabels ℕ) : Finset (FourLabels ℕ) :=
  ((Icc 1 (M-g*p.1.1) ×ˢ Icc 1 (M-g*p.1.2)) ×ˢ
    (Icc 1 (M-g*p.2.1) ×ˢ Icc 1 (M-g*p.2.2))).filter fun x =>
    Q (g*p.1.1) x.1.1 + Q (g*p.1.2) x.1.2 =
    Q (g*p.2.1) x.2.1 + Q (g*p.2.2) x.2.2

def splitLabels (u : FourLabels (ℕ × ℕ)) : Σ _ : FourLabels ℕ, FourLabels ℕ :=
  ⟨((u.1.1.1,u.1.2.1),(u.2.1.1,u.2.2.1)),
   ((u.1.1.2,u.1.2.2),(u.2.1.2,u.2.2.2))⟩

def joinLabels (v : Σ _ : FourLabels ℕ, FourLabels ℕ) : FourLabels (ℕ × ℕ) :=
  (((v.1.1.1,v.2.1.1),(v.1.1.2,v.2.1.2)),
    ((v.1.2.1,v.2.2.1),(v.1.2.2,v.2.2.2)))

theorem count (M g : ℕ) (S : Finset ℕ) :
    (labelled M g S).card = ∑ p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)), weight M p g := by
  change _ = ∑ p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)), (starts M g p).card
  rw [← card_sigma]
  refine card_nbij' splitLabels joinLabels ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro u hu
    simp only [mem_coe, labelled, mem_filter, mem_product, mem_term, freq_Q] at hu
    simp only [mem_coe, splitLabels, mem_sigma, starts, mem_product, mem_filter]
    obtain ⟨⟨⟨⟨hp,hx⟩,⟨hq,hy⟩⟩,⟨⟨hr,hz⟩,⟨hs,ht⟩⟩⟩,he⟩ := hu
    exact ⟨⟨⟨hp,hq⟩,⟨hr,hs⟩⟩,⟨⟨⟨hx,hy⟩,⟨hz,ht⟩⟩,he⟩⟩
  · intro v hv
    simp only [mem_coe, mem_sigma, starts, mem_product, mem_filter] at hv
    simp only [mem_coe, joinLabels, labelled, mem_filter, mem_product, mem_term, freq_Q]
    obtain ⟨⟨⟨hp,hq⟩,⟨hr,hs⟩⟩,⟨⟨⟨hx,hy⟩,⟨hz,ht⟩⟩,he⟩⟩ := hv
    exact ⟨⟨⟨⟨hp,hx⟩,⟨hq,hy⟩⟩,⟨⟨hr,hz⟩,⟨hs,ht⟩⟩⟩,he⟩

theorem count_sum (M : ℕ) (S G : Finset ℕ) :
    ∑ g ∈ G, (labelled M g S).card =
    ∑ p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)), ∑ g ∈ G, weight M p g := by
  simp_rw [count]
  rw [sum_comm]

theorem H_eq (M L : ℕ) (S : Finset ℕ) :
    H M L S = ((∑ p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)), ∑ g ∈ Icc 1 (M/L),
      weight M p g : ℕ) : ℝ) := by
  rw [H, ← count_sum, Nat.cast_sum]
  exact sum_congr rfl fun g _ => shift_fourth_count M g S

end Quartic.Tuple
end


/- File Reduction.lean -/
section
/-! Reduction of an integral coordinate matrix for a cubic restricted to a
rank-three lattice. A left inverse over the integers survives reduction. -/

set_option autoImplicit false

namespace Quartic.Reduction

abbrev Triple (F : Type) := Fin 3 → F

def unpack (x : Grid.Vec) : Fin 3 → ℤ := ![x.1, x.2.1, x.2.2]

def red (r : ℕ) (x : Grid.Vec) : Fin 3 → ZMod r :=
  fun i => (unpack x i : ZMod r)

def basis (B : Matrix (Fin 4) (Fin 3) ℤ) (x : Grid.Vec) : Four.Vec4 :=
  B.mulVec (unpack x)

def basisMod (B : Matrix (Fin 4) (Fin 3) ℤ) (r : ℕ) [Fact r.Prime] :
    (Fin 3 → ZMod r) →ₗ[ZMod r] (Fin 4 → ZMod r) :=
  (B.map (Int.castRingHom (ZMod r))).mulVecLin

theorem red_sub (r : ℕ) (x y : Grid.Vec) :
    red r (x - y) = red r x - red r y := by
  funext i
  fin_cases i <;> exact Int.cast_sub _ _

/-- Evaluating the cubic before or after reduction gives the same value. -/
theorem reduce_cubic (a : Four.Vec4) (B : Matrix (Fin 4) (Fin 3) ℤ)
    (r : ℕ) [Fact r.Prime] (x : Grid.Vec) :
    (Four.restricted a (basis B) x : ZMod r) =
      ∑ i, (a i : ZMod r) * (basisMod B r (red r x) i) ^ 3 := by
  have h (i : Fin 4) : (basis B x i : ZMod r) = basisMod B r (red r x) i :=
    RingHom.map_mulVec (Int.castRingHom (ZMod r)) B (unpack x) i
  simp only [Four.restricted, Four.C, Int.cast_sum, Int.cast_mul, Int.cast_pow, h]

/-- The integer left inverse is enough for injectivity at every prime. -/
theorem injective (B : Matrix (Fin 4) (Fin 3) ℤ) (N : Matrix (Fin 3) (Fin 4) ℤ)
    (h : N * B = 1) (r : ℕ) [Fact r.Prime] : Function.Injective (basisMod B r) := by
  let f := Int.castRingHom (ZMod r)
  have left : Function.LeftInverse (N.map f).mulVec (basisMod B r) := by
    intro x
    change (N.map f).mulVec ((B.map f).mulVec x) = x
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f),
      Matrix.one_mulVec]
  exact left.injective

/-- If the integral columns lie in the kernel of the linear form, so does
the entire image of the reduced matrix. -/
theorem linear (a : Four.Vec4) (B : Matrix (Fin 4) (Fin 3) ℤ)
    (h : ∀ j, ∑ i, (a i) ^ 3 * B i j = 0)
    (r : ℕ) [Fact r.Prime] (x : Fin 3 → ZMod r) :
    ∑ i, (a i : ZMod r) ^ 3 * basisMod B r x i = 0 := by
  have hc (j : Fin 3) : ∑ i, (a i : ZMod r) ^ 3 * (B i j : ZMod r) = 0 := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_zero] using
      congrArg (fun t : ℤ => (t : ZMod r)) (h j)
  simp only [basisMod, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hc, zero_mul]

end Quartic.Reduction
end


/- File TupleInject.lean -/
section
/-! Injection of a fixed ordered prime tuple into the enlarged
four-variable cubic count. The parity condition is discarded only after
the original ordered inputs are seen to be recoverable. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Finset
namespace Quartic.Tuple
open FourthDiff

/-- Positive integral coordinates of size at most 2M. -/
def box (M : ℕ) : Finset Four.Vec4 :=
  Fintype.piFinset fun _ => Icc (1:ℤ) (2 * (M:ℤ))

theorem box_bound (M : ℕ) : ∀ z ∈ box M, ∀ i, (z i).natAbs ≤ 2*M := by
  intro z hz i
  have h := mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
  omega

def midpoint (h x : ℕ) : ℤ := 2*(x:ℤ) + h

theorem midpoint_mem {h x M : ℕ} (hx : x ∈ Icc 1 (M - h)) :
    midpoint h x ∈ Icc (1:ℤ) (2*(M:ℤ)) := by
  rw [mem_Icc] at hx ⊢
  unfold midpoint
  omega

theorem midpoint_inj (h : ℕ) : Function.Injective (midpoint h) := by
  intro x y e
  unfold midpoint at e
  omega

abbrev QuadInput := (ℕ × ℕ) × (ℕ × ℕ)

def positions (p : QuadInput) (g : ℕ) (x : QuadInput) : Four.Vec4 :=
  ![midpoint (g*p.1.1) x.1.1, midpoint (g*p.1.2) x.1.2,
    midpoint (g*p.2.1) x.2.1, midpoint (g*p.2.2) x.2.2]

theorem positions_injective (p : QuadInput) (g : ℕ) : Function.Injective (positions p g) := by
  intro x y e
  exact Prod.ext
    (Prod.ext (midpoint_inj (g*p.1.1) (congrFun e 0)) (midpoint_inj (g*p.1.2) (congrFun e 1)))
    (Prod.ext (midpoint_inj (g*p.2.1) (congrFun e 2)) (midpoint_inj (g*p.2.2) (congrFun e 3)))

theorem shifted_quartic (g p x : ℕ) :
    2*Q (g*p) x = (g:ℤ)*((p:ℤ)*(midpoint (g*p) x)^3 +
      (g:ℤ)^2*((p:ℤ)^3*midpoint (g*p) x)) := by
  simp only [Q, fourth, midpoint, Nat.cast_add, Nat.cast_mul]
  ring

theorem cubic_equation {g : ℕ} (hg : 1 ≤ g) (p x : QuadInput)
    (hx : Q (g*p.1.1) x.1.1 + Q (g*p.1.2) x.1.2 =
          Q (g*p.2.1) x.2.1 + Q (g*p.2.2) x.2.2) :
    Four.C (coeff p) (positions p g x) +
      (g:ℤ)^2 * Four.L (coeff p) (positions p g x) = 0 := by
  apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega)
  calc
    _ = 2 * (Q (g*p.1.1) x.1.1 + Q (g*p.1.2) x.1.2) -
        2 * (Q (g*p.2.1) x.2.1 + Q (g*p.2.2) x.2.2) := by
      rw [mul_add (2:ℤ), mul_add (2:ℤ), shifted_quartic, shifted_quartic,
        shifted_quartic, shifted_quartic]
      simp [Four.C, Four.L, Fin.sum_univ_four, coeff, positions]
      ring
    _ = _ := by rw [hx, sub_self, mul_zero]

/-- Each g is retained. For a given g we use the injection x ↦ 2x+gp;
the target set has no parity condition and no original endpoint condition. -/
theorem weight_le (M : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) (G : Finset ℕ)
    (hg : ∀ g ∈ G, 1 ≤ g) :
    (∑ g ∈ G, weight M p g) ≤
      (((box M ×ˢ G).filter fun q =>
        Four.C (coeff p) q.1 + (q.2:ℤ)^2 * Four.L (coeff p) q.1 = 0).card) := by
  rw [card_filter, sum_product_right]
  apply sum_le_sum
  intro g h
  rw [← card_filter]
  unfold weight
  refine card_le_card_of_injOn (positions p g) ?_ (positions_injective p g).injOn
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := mem_product.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hl
  obtain ⟨h₃,h₄⟩ := mem_product.mp hr
  refine mem_filter.mpr ⟨?_, cubic_equation (hg g h) p x he⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  fin_cases i
  · exact midpoint_mem h₁
  · exact midpoint_mem h₂
  · exact midpoint_mem h₃
  · exact midpoint_mem h₄

end Quartic.Tuple
end


/- File Sixth.lean -/
section
/-! Interpolation on the same interval and with the same normalization.
The constant is uniform down to M = 1 for each positive ε. -/

set_option autoImplicit false
open MeasureTheory Filter Finset
noncomputable section
namespace Quartic.Lift
open Assembly FourierIntegral

def I6 (M : ℕ) : ℝ := ∫ a, ‖WeylShift.F M a‖ ^ 6 ∂circle

/-- The finitely many small M are covered by the divisor maximum at N⁴. -/
theorem F_fourth_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 1 ≤ M →
      (∫ a, ‖WeylShift.F M a‖ ^ 4 ∂circle) ≤ B * (M:ℝ)^(2 + ε) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (DivisorGrowth.maxTau_pow_le 4 ε hε)
  let B : ℝ := 2 + (maxTau (N^4) : ℝ)
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro M hM
  have h1 : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have hpos := zero_lt_one.trans_le h1
  have he : (1:ℝ) ≤ (M:ℝ)^ε := Real.one_le_rpow h1 hε.le
  have ht : 1 + (maxTau (M^4) : ℝ) ≤ B * (M:ℝ)^ε := by
    by_cases h : N ≤ M
    · calc
        _ ≤ 2 * (M:ℝ)^ε := by linarith only [he, hN M h]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold B; simp) (by positivity)
    · have hsmall : maxTau (M^4) ≤ maxTau (N^4) := by
        unfold maxTau
        refine Finset.sup_le_iff.mpr fun n hn => ?_
        exact maxTau_bound (mem_Icc.mp hn).1
          ((mem_Icc.mp hn).2.trans (Nat.pow_le_pow_left (le_of_not_ge h) 4))
      have hs : (maxTau (M^4) : ℝ) ≤ (maxTau (N^4) : ℝ) := by exact_mod_cast hsmall
      exact le_trans (show 1 + (maxTau (M^4) : ℝ) ≤ B by unfold B; linarith only [hs])
        (le_mul_of_one_le_right (by unfold B; positivity) he)
  apply (F_fourth M).trans
  rw [Real.rpow_add hpos, Real.rpow_two, mul_comm ((M:ℝ)^2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

theorem sixth_from_eighth
    (h8 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      I8 M ≤ C*(M:ℝ)^((44:ℝ)/9+ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      I6 M ≤ C*(M:ℝ)^((31:ℝ)/9+ε) := by
  intro ε hε
  obtain ⟨B, hB, h4⟩ := F_fourth_uniform ε hε
  obtain ⟨C, hC, h8'⟩ := h8 ε hε
  refine ⟨Real.sqrt (B * C), by positivity, ?_⟩
  intro M hM
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have h6 : 0 ≤ I6 M := integral_nonneg (fun _ => by positivity)
  have hn : 0 ≤ I8 M := integral_nonneg (fun _ => by positivity)
  refine (pow_le_pow_iff_left₀ h6 (by positivity) (by decide : 2 ≠ 0)).mp ?_
  calc
    _ ≤ _ := sixth_sq M
    _ ≤ B * (M:ℝ)^(2 + ε) * (C * (M:ℝ)^((44:ℝ)/9 + ε)) :=
      mul_le_mul (h4 M hM) (h8' M hM) hn (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm B, ← Real.rpow_add hm, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_mul_natCast hm.le]
      congr 2
      push_cast
      ring

end Quartic.Lift
end
end


/- File H_upper.lean -/
section
/-! Bounding the shifted fourth moments by separating exceptional tuples.
For exceptional tuples the four shifts need not agree. Each of their individual
energies suffices by the mixed-energy inequality. -/

set_option autoImplicit false
open Finset
namespace Quartic.Tuple
open Quartic.FourthDiff Quartic.Assembly

/-- A fixed positive shift and a tuple with positive entries. -/
theorem weight_bound (M g : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ))
    (hg : 0 < g) (hp : 0 < p.1.1 ∧ 0 < p.1.2 ∧ 0 < p.2.1 ∧ 0 < p.2.2) :
    weight M p g ≤ (1 + maxTau (M^4)) * M^2 := by
  have term (q : ℕ) (hq : 0 < q) :
      energy (Icc 1 (M-g*q)) (Q (g*q)) ≤ (1 + maxTau (M^4)) * M^2 := by
    refine (Q_energy M (g*q) _ (Nat.mul_pos hg hq) ?_).trans ?_
    · intro x hx
      obtain ⟨_, _⟩ := mem_Icc.mp hx
      omega
    · apply Nat.mul_le_mul_left
      rw [Nat.card_Icc]
      exact Nat.pow_le_pow_left (by omega) _
  exact MixedEnergy.bound _ _ _ _ _ _ _ _ _ (term _ hp.1) (term _ hp.2.1)
    (term _ hp.2.2.1) (term _ hp.2.2.2)

/-- Summed weight without imposing any signed nonvanishing condition. -/
theorem weight_sum_bound (M P : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ))
    (hp : 0 < p.1.1 ∧ 0 < p.1.2 ∧ 0 < p.2.1 ∧ 0 < p.2.2) :
    (∑ g ∈ Icc 1 (M/P), weight M p g) ≤ M/P * ((1 + maxTau (M^4)) * M^2) := by
  calc
    _ ≤ ∑ _g ∈ Icc 1 (M/P), (1 + maxTau (M^4)) * M^2 :=
      sum_le_sum fun g h => weight_bound M g p (mem_Icc.mp h).1 hp
    _ = _ := by simp

/-- A finite sum with one uniform estimate on the exceptional set and
another on its complement. -/
theorem split_sum {α : Type*} (T : Finset α) (bad : α → Prop) [DecidablePred bad]
    (w : α → ℝ) {U J : ℝ} (hj : 0 ≤ J)
    (hu : ∀ p ∈ T, w p ≤ U) (hc : ∀ p ∈ T, ¬ bad p → w p ≤ J) :
    ∑ p ∈ T, w p ≤ ((T.filter bad).card : ℝ) * U + (T.card : ℝ) * J := by
  calc
    _ ≤ ∑ p ∈ T, ((if bad p then U else 0) + J) := by
      refine sum_le_sum fun p hp => ?_
      by_cases h : bad p
      · rw [ite_eq_left h]
        exact (hu p hp).trans (le_add_of_nonneg_right hj)
      · rw [ite_eq_right h, zero_add]
        exact hc p hp h
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]; simp

/-- Assemble the two tuple estimates. The input J is uniform over all
nonexceptional tuples and includes the sum over the shift multiplier g. -/
theorem H_upper (M P : ℕ) (hP : 1 ≤ P) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p ≤ 2*P) (J : ℝ) (hj : 0 ≤ J)
    (hc : ∀ p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)),
      (∀ s : Fin 4 → Bool, Good.signed (coeff p) s ≠ 0) →
      ((∑ g ∈ Icc 1 (M/P), weight M p g : ℕ) : ℝ) ≤ J) :
    FourierIntegral.H M P S ≤
      16 * ((1 + (maxTau ((2*P)^4) : ℝ)) * (2 * (P : ℝ))^2) *
        ((M/P : ℕ) : ℝ) * ((1 + (maxTau (M^4) : ℝ)) * (M : ℝ)^2) +
        (2 * (P : ℝ))^4 * J := by
  let T := (S ×ˢ S) ×ˢ (S ×ˢ S)
  let bad := fun p => ∃ s : Fin 4 → Bool, Good.signed (coeff p) s = 0
  have hcard : S.card ≤ 2*P := by
    have sub : S ⊆ Icc 1 (2*P) := fun p hp =>
      mem_Icc.mpr ⟨hP.trans (hS p hp).2.1, (hS p hp).2.2⟩
    simpa using card_le_card sub
  have all : (T.card : ℝ) ≤ (2 * (P : ℝ))^4 := by
    have eq : T.card = S.card^4 := by
      simp only [T, card_product]
      ring
    rw [eq]
    exact_mod_cast Nat.pow_le_pow_left hcard 4
  have exc : ((T.filter bad).card : ℝ) ≤
      16 * ((1 + (maxTau ((2*P)^4) : ℝ)) * (2 * (P : ℝ))^2) := by
    have n : (T.filter bad).card ≤ 16 * ((1 + maxTau ((2*P)^4)) * (2*P)^2) :=
      (exceptional S P (fun p hp => (hS p hp).2.2)).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 2)))
    exact_mod_cast n
  let U := ((M/P : ℕ) : ℝ) * ((1 + (maxTau (M^4) : ℝ)) * (M : ℝ)^2)
  let w := fun p => ((∑ g ∈ Icc 1 (M/P), weight M p g : ℕ) : ℝ)
  have hu : ∀ p ∈ T, w p ≤ U := by
    intro p hp
    simp only [T, mem_product] at hp
    have key := weight_sum_bound M P p
      ⟨(hS _ hp.1.1).1.pos, (hS _ hp.1.2).1.pos, (hS _ hp.2.1).1.pos, (hS _ hp.2.2).1.pos⟩
    unfold w U
    exact_mod_cast key
  rw [H_eq, Nat.cast_sum]
  refine (split_sum T bad w hj hu (fun p hp h =>
    hc p hp (fun s hs => h ⟨s, hs⟩))).trans ?_
  rw [mul_assoc (16 * _)]
  exact add_le_add (mul_le_mul_of_nonneg_right exc (by unfold U; positivity : 0 ≤ U))
    (mul_le_mul_of_nonneg_right all hj)

end Quartic.Tuple
end


/- File ConcretePlane.lean -/
section
/-! Construct every field and incidence datum for the restricted integral cubic. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace Quartic.ConcretePlane
open Grid Kernel Rect Reduction PlaneCounts

variable {r : ℕ} [Fact r.Prime]

def code (r : ℕ) [Fact r.Prime] : ZMod r ≃ Fin r :=
  Fintype.equivFinOfCardEq (ZMod.card r)

def residues (r : ℕ) [Fact r.Prime] (x : Vec) : Fin r × Fin r × Fin r :=
  (code r (red r x 0),code r (red r x 1),code r (red r x 2))

theorem coords (x y : Vec) :
    eqK (residues r) x y = (if red r (x-y) = 0 then 1 else 0) := by
  have e : residues r x = residues r y ↔ red r (x-y) = 0 := by
    rw [red_sub, sub_eq_zero]
    simp only [residues, Prod.mk.injEq, Equiv.apply_eq_iff_eq]
    constructor
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    · intro h
      rw [h]
      exact ⟨rfl,rfl,rfl⟩
  simp only [eqK, e]

theorem coord_mask (x y : Vec) :
    eqK (residues r) x y = Expansion.mask r (x.1-y.1) (x.2.1-y.2.1) (x.2.2-y.2.2) := by
  rw [coords]
  have e : red r (x-y) = 0 ↔
      (r:ℤ) ∣ x.1-y.1 ∧ (r:ℤ) ∣ x.2.1-y.2.1 ∧ (r:ℤ) ∣ x.2.2-y.2.2 := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
  simp only [Expansion.mask, e]

abbrev Line (r : ℕ) [Fact r.Prime] := Ln (ZMod r) (Fin 3 → ZMod r)

def form (l : Line r) (x : Vec) : Fin r := code r (l.rep (red r x))

theorem test (l : Line r) (x y : Vec) : eqK (form l) x y =
    if l.rep (red r (x-y)) = 0 then 1 else 0 := by
  simp only [eqK, form, Equiv.apply_eq_iff_eq, red_sub, map_sub, sub_eq_zero]

theorem cubic_test (a : Four.Vec4) (B : Matrix (Fin 4) (Fin 3) ℤ) (x y : Vec) :
    relation (Four.restricted a (basis B)) r x y =
      if Secant.cubic (fun i => (a i : ZMod r)) (basisMod B r) (red r (x-y)) = 0
        then 1 else 0 := by
  simp only [relation, ← ZMod.intCast_zmod_eq_zero_iff_dvd, reduce_cubic, Secant.cubic]

theorem construct (a : Four.Vec4) (B : Matrix (Fin 4) (Fin 3) ℤ)
    (N : Matrix (Fin 3) (Fin 4) ℤ)
    (hb : ∀ j, ∑ i, (a i)^3 * B i j = 0) (hn : N * B = 1) (hr : ¬ r ∣ Good.E a) :
    Nonempty (Cubic.PlaneData (Four.restricted a (basis B)) r) := by
  classical
  let : Fintype (Pt (ZMod r) (Fin 3 → ZMod r)) := Fintype.ofFinite _
  have : Finite (Module.Dual (ZMod r) (Fin 3 → ZMod r)) :=
    Finite.of_injective (fun f => ⇑f) (fun _ _ h => LinearMap.ext (congrFun h))
  let : Fintype (Line r) := Fintype.ofFinite _
  have dim : Module.finrank (ZMod r) (Fin 3 → ZMod r) = 3 := by simp
  have sz : Fintype.card (Line r) = r^2+r+1 := by
    simpa only [ZMod.card] using Pencil.total dim
  have : Nonempty (Line r) := Fintype.card_pos_iff.mp (by rw [sz]; omega)
  let enc : Line r → ℕ := fun l => (Fintype.equivFin (Line r) l).val
  have hi : Function.Injective enc := fun _ _ h =>
    (Fintype.equivFin (Line r)).injective (Fin.ext h)
  let dec := Function.invFun enc
  have ed (l : Line r) : dec (enc l) = l := Function.leftInverse_invFun hi l
  let b := fun i => (a i : ZMod r)
  let Z := zeros b (basisMod B r)
  obtain ⟨h₆,ha,hav⟩ := Good.good a hr
  have hd := three dim b (basisMod B r) h₆ ha hav
    (Reduction.injective B N hn r) (Reduction.linear a B hb r)
  have hp (p : Pt (ZMod r) (Fin 3 → ZMod r)) :
      (univ.filter fun l : Line r => incident l p = true).card = r+1 := by
    simpa only [ZMod.card] using pencil_size dim p
  refine ⟨⟨residues r, coord_mask, univ.image enc, fun i => form (dec i),
    Z.card, fun i => Flags.weight Z incident (dec i), ?_,
    Flags.cap Z incident hp (Nat.Prime.pos (Fact.out : r.Prime)) sz hd,
    fun i _ => hd (dec i), ?_, ?_, ?_⟩⟩
  · rw [card_image_of_injective _ hi, card_univ, sz]
  · rw [sum_image hi.injOn]
    simp only [ed]
    exact Flags.flags Z incident hp
  · intro x y
    rw [sum_image hi.injOn]
    simp only [ed, test, coords]
    simpa only [ZMod.card] using raw dim (red r (x-y))
  · intro x y
    rw [sum_image hi.injOn]
    simp only [ed, test, coords, cubic_test]
    simpa only [ZMod.card] using weighted dim b (basisMod B r) (red r (x-y))

end Quartic.ConcretePlane
end
end


/- File LatticeChart.lean -/
section
/-! From a reduced integral basis to a single set of three widths and a
possibly different centre for every value of the linear form. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Finset
namespace Quartic.LatticeChart

def pack (x : Fin 3 → ℤ) : Grid.Vec := (x 0, x 1, x 2)

theorem unpack_pack (x : Fin 3 → ℤ) : Reduction.unpack (pack x) = x := by
  funext i
  fin_cases i <;> rfl

/-- One representative for each nonempty layer. Empty layers impose no
condition and may use the zero vector. -/
theorem representatives (a : Four.Vec4) (A : Finset Four.Vec4) :
    ∃ ref : ℤ → Four.Vec4, ∀ z ∈ A, ref (Four.L a z) ∈ A ∧
      Four.L a (ref (Four.L a z)) = Four.L a z := by
  have ex (t : ℤ) : ∃ w : Four.Vec4, (∃ z ∈ A, Four.L a z = t) →
      w ∈ A ∧ Four.L a w = t := by
    by_cases he : ∃ z ∈ A, Four.L a z = t
    · obtain ⟨z,hz⟩ := he
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (he h).elim⟩
  choose ref h using ex
  exact ⟨ref, fun z hz => h _ ⟨z,hz,rfl⟩⟩

/-- The squared length of a difference within the original box. -/
theorem lengthDiff {M : ℕ} {z w : Four.Vec4}
    (hz : ∀ i, (z i).natAbs ≤ 2*M) (hw : ∀ i, (w i).natAbs ≤ 2*M) :
    (∑ i, ((z - w) i)^2) ≤ 64*(M : ℤ)^2 := by
  calc
    _ ≤ ∑ _i : Fin 4, (4*(M : ℤ))^2 := by
      apply sum_le_sum
      intro i _
      have hd : ((z - w) i).natAbs ≤ 4*M := by
        rw [Pi.sub_apply, sub_eq_add_neg]
        apply (Int.natAbs_add_le _ _).trans
        rw [Int.natAbs_neg]
        exact (Nat.add_le_add (hz i) (hw i)).trans_eq (by ring)
      rw [← Int.natAbs_pow_two]
      exact_mod_cast Nat.pow_le_pow_left hd 2
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_cast; ring

/-- Convert the integer Gram determinant constraints to the natural-number
input of the joint width bound. -/
theorem box {M P : ℕ} (B : Matrix (Fin 4) (Fin 3) ℤ)
    (hP : 1 ≤ P) (hM : P^3 ≤ M)
    (hlo : (P:ℤ)^6 ≤ (Bᵀ*B).det) (hhi : (Bᵀ*B).det ≤ 256*(P:ℤ)^6)
    (hprod : (∏ j, ∑ i, (B i j)^2) ≤ 8 * (Bᵀ*B).det) :
    ∃ W : Fin 3 → ℕ, (∀ j, 1 ≤ W j ∧ W j ≤ 64*M*P^3) ∧
      (∀ x : Fin 3 → ℤ, (∑ i, (B.mulVec x i)^2) ≤ 64*(M:ℤ)^2 →
        ∀ j, 2*(x j).natAbs ≤ W j) ∧ (∏ j, W j)*P^3 ≤ 1000000*M^3 := by
  let d : Fin 3 → ℕ := fun j => (LatticeWidth.lenSq B j).toNat
  have hd (j : Fin 3) : (d j : ℤ) = LatticeWidth.lenSq B j :=
    Int.toNat_of_nonneg (sum_nonneg fun i _ => sq_nonneg _)
  have hc : ((∏ j, d j : ℕ) : ℤ) = ∏ j, LatticeWidth.lenSq B j := by
    rw [Nat.cast_prod]
    exact prod_congr rfl (fun j _ => hd j)
  have hlo' : P^6 ≤ ∏ j, d j := by
    have h := hlo.trans (LatticeWidth.gram B)
    rw [← hc] at h
    exact_mod_cast h
  have hhi' : (∏ j, d j) ≤ 2048*P^6 := by
    have h : (∏ j, LatticeWidth.lenSq B j) ≤ 2048*(P:ℤ)^6 := by
      refine hprod.trans ?_
      exact (mul_le_mul_of_nonneg_left hhi (by decide : (0 : ℤ) ≤ 8)).trans_eq (by ring)
    rw [← hc] at h
    exact_mod_cast h
  have hp : 0 < (P:ℤ)^6 := by exact_mod_cast Nat.one_le_pow 6 P hP
  have hpos (j : Fin 3) : 1 ≤ d j := by
    have hg : 0 < ∏ j, d j := (Nat.one_le_pow 6 P hP).trans hlo'
    exact Nat.pos_of_ne_zero (fun h => hg.ne' (prod_eq_zero (mem_univ j) h))
  obtain ⟨W,hW,hw,hvol⟩ := LatticeReduce.widths M P d hM hP hpos hlo' hhi'
  refine ⟨W,hW,?_,hvol⟩
  intro x hx j
  apply hw j
  rw [hd]
  refine (LatticeWidth.bound B (hp.trans_le hlo) hprod x j).trans ?_
  exact (mul_le_mul_of_nonneg_left hx (by decide : (0 : ℤ) ≤ 8)).trans_eq (by ring)

theorem chart (a u : Four.Vec4) (A : Finset Four.Vec4) (M P : ℕ)
    (B : Matrix (Fin 4) (Fin 3) ℤ) (N : Matrix (Fin 3) (Fin 4) ℤ)
    (hP : 1 ≤ P) (hM : P^3 ≤ M) (hz : ∀ z ∈ A, ∀ i, (z i).natAbs ≤ 2*M)
    (hrep : ∀ z : Four.Vec4, B.mulVec (N.mulVec z) + Four.L a z • u = z)
    (hlo : (P:ℤ)^6 ≤ (Bᵀ*B).det) (hhi : (Bᵀ*B).det ≤ 256*(P:ℤ)^6)
    (hprod : (∏ j, ∑ i, (B i j)^2) ≤ 8 * (Bᵀ*B).det) :
    ∃ (coord : Four.Vec4 → Grid.Vec) (center : ℤ → Grid.Vec) (X Y Z : ℕ),
      1 ≤ X ∧ 1 ≤ Y ∧ 1 ≤ Z ∧
      X ≤ 64*M*P^3 ∧ Y ≤ 64*M*P^3 ∧ Z ≤ 64*M*P^3 ∧
      (X*Y*Z)*P^3 ≤ 1000000*M^3 ∧
      (∀ z ∈ A, ∀ i, z i = Four.L a z * u i + Reduction.basis B (coord z) i) ∧
      (∀ z ∈ A, 2*((coord z).1 - (center (Four.L a z)).1).natAbs ≤ X ∧
        2*((coord z).2.1 - (center (Four.L a z)).2.1).natAbs ≤ Y ∧
        2*((coord z).2.2 - (center (Four.L a z)).2.2).natAbs ≤ Z) := by
  obtain ⟨ref,href⟩ := representatives a A
  obtain ⟨W,hW,hw,hvol⟩ := box B hP hM hlo hhi hprod
  rw [Fin.prod_univ_three] at hvol
  let coord : Four.Vec4 → Grid.Vec := fun z => pack (N.mulVec z)
  refine ⟨coord, fun t => coord (ref t), W 0, W 1, W 2, (hW 0).1, (hW 1).1, (hW 2).1,
    (hW 0).2, (hW 1).2, (hW 2).2, hvol, ?_, ?_⟩
  · intro z _ i
    simp only [coord, Reduction.basis, unpack_pack]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm] using (congrFun (hrep z) i).symm
  · intro z h
    let w := ref (Four.L a z)
    have hwA : w ∈ A := (href z h).1
    have hL : Four.L a w = Four.L a z := (href z h).2
    have eq : B.mulVec (N.mulVec z - N.mulVec w) = z - w := by
      rw [Matrix.mulVec_sub]
      have h₁ := hrep z
      have h₂ := hrep w
      rw [hL] at h₂
      exact (add_sub_add_right_eq_sub _ _ (Four.L a z • u)).symm.trans
        (congrArg₂ (· - ·) h₁ h₂)
    have hlen : (∑ i, (B.mulVec (N.mulVec z - N.mulVec w) i)^2) ≤ 64*(M:ℤ)^2 := by
      rw [eq]
      exact lengthDiff (hz z h) (hz w hwA)
    exact ⟨hw _ hlen 0, hw _ hlen 1, hw _ hlen 2⟩

end Quartic.LatticeChart
end


/- File CubicBound.lean -/
section
/-! A uniform finite Proposition 3, with all lattice and incidence inputs proved. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Finset
noncomputable section
namespace Quartic.PropThree
open Assembly Four

def bad (P : ℕ) : ℕ := 6 * (2*P)^4 * (4*(2*P)^4)^16

def cost (M P R j k : ℕ) : ℝ :=
  let T := 64*M*P^3
  3 * (8*(maxTau T:ℝ)^4) * ((maxTau T:ℝ) *
    (4 * (1000000*(M:ℝ)^3/(P:ℝ)^3) * ((maxTau ((bad P*T)^j):ℝ) * ((R:ℝ)+1)) * (k+1)
      + 4 * (T:ℝ)^2))

theorem cost_nonneg (M P R j k : ℕ) : 0 ≤ cost M P R j k := by
  unfold cost
  dsimp only
  positivity

theorem mono_tau {x y : ℕ} (h : x ≤ y) : (maxTau x : ℝ) ≤ maxTau y := by
  exact_mod_cast (sup_mono (f := fun n : ℕ => n.divisors.card) (Icc_subset_Icc_right h) :
    maxTau x ≤ maxTau y)

theorem count (A : Finset Vec4) (G : Finset ℕ) (a : Vec4) {M P R j k : ℕ}
    (hP : 1 ≤ P) (hM : P^3 ≤ M) (ha : ∀ i, (a i).natAbs.Prime)
    (hlo : ∀ i, P ≤ (a i).natAbs) (hhi : ∀ i, (a i).natAbs ≤ 2*P)
    (hs : ∀ s : Fin 4 → Bool, Good.signed a s ≠ 0)
    (hz' : ∀ z ∈ A, ∀ i, (z i).natAbs ≤ 2*M)
    (hg : G.card ≤ 64*M*P^3)
    (hj : 0 < j) (hr : 64*M*P^3 ≤ R^j) (hk : 64*M*P^3 ≤ 2^k) :
    (((A ×ˢ G).filter fun q => C a q.1 + (q.2 : ℤ)^2 * L a q.1 = 0).card : ℝ) ≤
      cost M P R j k := by
  obtain ⟨B,N,u,hb,hn,hrep,hd₁,hd₂,hprod⟩ :=
    LatticeBase.prime_reduced a P hP ha hlo hhi hs
  obtain ⟨coord,center,X,Y,Z,hx,hy,hz,hX,hY,hZ,hvol,rep,width⟩ :=
    LatticeChart.chart a u A M P B N hP hM hz' hrep hd₁ hd₂ hprod
  have he := Good.E_pos a (fun i => Int.natAbs_pos.mp (ha i).pos) hs
  have hf := count_four A G a u (Reduction.basis B) coord center hhi hz'
    le_rfl hg he.ne' hj hr hk hx hy hz hX hY hZ rep width
    (fun r hp h _ => by
      have : Fact r.Prime := ⟨hp⟩
      exact ConcretePlane.construct a B N hb hn h)
  have hv : (X:ℝ)*Y*Z ≤ 1000000*(M:ℝ)^3/(P:ℝ)^3 := by
    apply (le_div_iff₀ (by have : 0 < P := hP; positivity)).mpr
    exact_mod_cast hvol
  have hτ := mono_tau (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right (64*M*P^3) (show Good.E a ≤ bad P from Good.E_bound a hhi)) j)
  refine hf.trans ?_
  unfold cost
  dsimp only
  gcongr

theorem tuple (S : Finset ℕ) {M P R j k : ℕ}
    (hP : 1 ≤ P) (hM : P^3 ≤ M)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p ≤ 2*P)
    (hj : 0 < j) (hr : 64*M*P^3 ≤ R^j) (hk : 64*M*P^3 ≤ 2^k)
    (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)))
    (hs : ∀ s : Fin 4 → Bool, Good.signed (Tuple.coeff p) s ≠ 0) :
    ((∑ g ∈ Icc 1 (M/P), Tuple.weight M p g : ℕ) : ℝ) ≤ cost M P R j k := by
  simp only [mem_product] at hp
  have hc (i : Fin 4) : (Tuple.coeff p i).natAbs ∈ S := by
    fin_cases i <;> simp [Tuple.coeff, hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have ht (i : Fin 4) := hS _ (hc i)
  have hg : (Icc 1 (M/P)).card ≤ 64*M*P^3 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.div_le_self _ _).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 P hP)))
  refine le_trans (Nat.cast_le.mpr (Tuple.weight_le M p (Icc 1 (M/P))
    (fun _ h => (mem_Icc.mp h).1))) ?_
  exact count _ _ _ hP hM (fun i => (ht i).1) (fun i => (ht i).2.1)
    (fun i => (ht i).2.2) hs (Tuple.box_bound M) hg hj hr hk

end Quartic.PropThree
end
end


/- File FiniteMoment.lean -/
section
/-! The finite estimate and a specialization to a power scale.
All costs are displayed before any limit argument is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Finset
namespace Quartic.Moment
open Assembly FourierIntegral PropThree Lift

def primes (P : ℕ) := (Icc P (2*P)).filter Nat.Prime

def mass (P : ℕ) := ∑ p ∈ primes P, (1:ℝ)/p

theorem total (M P R j k : ℕ) (hP : 1 ≤ P) (hM : P^9 ≤ M)
    (hj : 0 < j) (hr : 64*M*P^3 ≤ R^j) (hk : 64*M*P^3 ≤ 2^k) :
    H M P (primes P) ≤
      16 * ((1 + (maxTau ((2*P)^4) : ℝ)) * (2 * (P : ℝ))^2) *
        ((M/P : ℕ) : ℝ) * ((1 + (maxTau (M^4) : ℝ)) * (M : ℝ)^2) +
        (2 * (P : ℝ))^4 * cost M P R j k := by
  have hS (p : ℕ) (h : p ∈ primes P) : p.Prime ∧ P ≤ p ∧ p ≤ 2*P :=
    ⟨(mem_filter.mp h).2, mem_Icc.mp (mem_filter.mp h).1⟩
  have hm : P^3 ≤ M := (Nat.pow_le_pow_right hP (by decide : 3 ≤ 9)).trans hM
  exact Tuple.H_upper _ _ hP _ hS _ (cost_nonneg _ _ _ _ _) (tuple _ hP hm hS hj hr hk)

theorem regular_bound (n P j : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ P)
    (ht : (maxTau (64*P^9*P^3) : ℝ) ≤ n)
    (hb : (maxTau ((bad P*(64*P^9*P^3))^j):ℝ) ≤ n) :
    cost (P^9) P (n^13) j n ≤ 1000000000 * (n:ℝ)^20 * (P:ℝ)^24 := by
  have hp' : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P from hp)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv : 1000000*((P:ℝ)^9)^3/(P:ℝ)^3 = 1000000*(P:ℝ)^24 := by
    field_simp
  have hr : ((n^13 : ℕ):ℝ)+1 ≤ 2*(n:ℝ)^13 := by
    push_cast
    linarith [one_le_pow₀ hn' (n := 13)]
  have hk : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith
  have ht' : ((64*P^9*P^3:ℕ):ℝ) = 64*(P:ℝ)^12 := by push_cast; ring
  have h₁ : ((P^9:ℕ):ℝ) = (P:ℝ)^9 := by push_cast; rfl
  unfold cost
  dsimp only
  rw [h₁, hv, ht']
  calc
    _ ≤ 3 * (8*(n:ℝ)^4) * ((n:ℝ) *
        (4 * (1000000*(P:ℝ)^24) * ((n:ℝ) * (2*(n:ℝ)^13)) * (2*(n:ℝ))
          + 4 * (64*(P:ℝ)^12)^2)) := by gcongr
    _ = 384000000 * (n:ℝ)^20 * (P:ℝ)^24 + 393216 * (n:ℝ)^5 * (P:ℝ)^24 := by ring
    _ ≤ 384000000 * (n:ℝ)^20 * (P:ℝ)^24 + 393216 * (n:ℝ)^20 * (P:ℝ)^24 := by
      gcongr
      norm_num
    _ ≤ _ := by linarith [show 0 ≤ (n:ℝ)^20 * (P:ℝ)^24 by positivity]

theorem H_bound (n P j : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ P) (hj : 0 < j)
    (hr : 64*P^9*P^3 ≤ (n^13)^j) (hk : 64*P^9*P^3 ≤ 2^n)
    (ht : (maxTau (64*P^9*P^3) : ℝ) ≤ n)
    (hb : (maxTau ((bad P*(64*P^9*P^3))^j):ℝ) ≤ n)
    (hq : (maxTau ((2*P)^4) : ℝ) ≤ n) (hm : (maxTau ((P^9)^4) : ℝ) ≤ n) :
    H (P^9) P (primes P) ≤ 17000000000 * (n:ℝ)^20 * (P:ℝ)^28 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq' : 1+(maxTau ((2*P)^4) : ℝ) ≤ 2*(n:ℝ) := by linarith
  have hm' : 1+(maxTau ((P^9)^4) : ℝ) ≤ 2*(n:ℝ) := by linarith
  have hd : ((P^9/P:ℕ):ℝ) = (P:ℝ)^8 := by
    rw [show P^9 = P^8 * P from pow_succ P 8, Nat.mul_div_cancel _ hp, Nat.cast_pow]
  have hc := regular_bound _ _ _ hn hp ht hb
  refine (total _ _ _ _ _ hp le_rfl hj hr hk).trans ?_
  rw [hd, Nat.cast_pow P 9]
  calc
    _ ≤ 16 * ((2*(n:ℝ)) * (2 * (P : ℝ))^2) * (P:ℝ)^8 *
        (2*(n:ℝ) * ((P:ℝ)^9)^2) +
        (2 * (P : ℝ))^4 * (1000000000 * (n:ℝ)^20 * (P:ℝ)^24) := by gcongr
    _ = 256 * (n:ℝ)^2 * (P:ℝ)^28 + 16000000000 * (n:ℝ)^20 * (P:ℝ)^28 := by ring
    _ ≤ 256 * (n:ℝ)^20 * (P:ℝ)^28 + 16000000000 * (n:ℝ)^20 * (P:ℝ)^28 := by
      gcongr
      norm_num
    _ ≤ _ := by linarith [show 0 ≤ (n:ℝ)^20 * (P:ℝ)^28 by positivity]

theorem scale (n P j : ℕ) (hn : 18000000000 ≤ n) (hp : 1 ≤ P) (hj : 0 < j)
    (hr : 64*P^9*P^3 ≤ (n^13)^j) (hk : 64*P^9*P^3 ≤ 2^n)
    (ht : (maxTau (64*P^9*P^3) : ℝ) ≤ n)
    (hb : (maxTau ((bad P*(64*P^9*P^3))^j):ℝ) ≤ n)
    (hq : (maxTau ((2*P)^4) : ℝ) ≤ n) (hm : (maxTau ((P^9)^4) : ℝ) ≤ n)
    (hw : 0 < mass P) (hw' : 32/(mass P)^2 ≤ (n:ℝ)) :
    I8 (P^9) ≤ (n:ℝ)^100 * (P:ℝ)^44 := by
  have hn₀ : 1 ≤ n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn₀
  have h₁ : 1+(maxTau ((P^9)^4) : ℝ) ≤ 2*(n:ℝ) := by linarith
  have h₂ : 1+2*(maxTau ((P^9)^4) : ℝ) ≤ 3*(n:ℝ) := by linarith
  have hd : ((P^9/P:ℕ):ℝ) = (P:ℝ)^8 := by
    rw [show P^9 = P^8 * P from pow_succ P 8, Nat.mul_div_cancel _ hp, Nat.cast_pow]
  have hH := H_bound _ _ _ hn₀ hp hj hr hk ht hb hq hm
  have hH₀ : 0 ≤ H (P^9) P (primes P) := by rw [Tuple.H_eq]; positivity
  refine (equation_four (M := P^9) (P := primes P) hp (filter_subset _ _) rfl hw le_rfl).trans ?_
  rw [hd, Nat.cast_pow P 9]
  calc
    _ ≤ 2*(n:ℝ)*(2*n)*(3*n)*(P:ℝ)^8*((P:ℝ)^9)^4 +
          (n:ℝ)^2*n*((P:ℝ)^8)^2*(17000000000 * (n:ℝ)^20 * (P:ℝ)^28) := by
      unfold mass at hw'
      gcongr
    _ = 12 * (n:ℝ)^3 * (P:ℝ)^44 + 17000000000 * (n:ℝ)^23 * (P:ℝ)^44 := by ring
    _ ≤ 12 * (n:ℝ)^23 * (P:ℝ)^44 + 17000000000 * (n:ℝ)^23 * (P:ℝ)^44 := by
      gcongr
      norm_num
    _ = 17000000012 * (n:ℝ)^23 * (P:ℝ)^44 := by ring
    _ ≤ (n:ℝ) * (n:ℝ)^23 * (P:ℝ)^44 := by
      have hh : 17000000012 ≤ (n:ℝ) := by exact_mod_cast (by omega : 17000000012 ≤ n)
      gcongr
    _ = (n:ℝ)^24 * (P:ℝ)^44 := by ring
    _ ≤ _ := by
      gcongr
      norm_num

end Quartic.Moment
end
end


/- File UniformCubic.lean -/
section
/-! The asymptotic estimate of Proposition 3 for every M and P satisfying
1 ≤ P and P³ ≤ M. The implicit constant depends only on ε. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset
namespace Quartic.PropThree
open Assembly Four

theorem scalar_cost {x y n u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 1 ≤ n)
    (hu : 0 ≤ u) (hu' : u ≤ n) (hv : 0 ≤ v) (hv' : v ≤ n) :
    3 * (8*u^4) * (u * (4 * (1000000*x) * (v * (n^3+1)) * (n+1) + 16384*y)) ≤
      384000000 * n^10 * (x+y) := by
  have h₁ : n^3+1 ≤ 2*n^3 := by linarith only [one_le_pow₀ hn (n := 3)]
  have h₂ : n+1 ≤ 2*n := by linarith only [hn]
  have h₃ : 16384*y ≤ 16000000*n^5*y := by
    apply mul_le_mul_of_nonneg_right _ hy
    linarith only [one_le_pow₀ hn (n := 5)]
  calc
    _ ≤ 3 * (8*n^4) * (n * (4 * (1000000*x) * (n * (2*n^3)) * (2*n) +
        16000000*n^5*y)) := by
      gcongr
    _ = _ := by ring

theorem scaled_cost {M P n d : ℕ} (hn : 1 ≤ n)
    (h₁ : (maxTau (64*M*P^3) : ℝ) ≤ n)
    (h₂ : (maxTau ((bad P * (64*M*P^3))^d) : ℝ) ≤ n) :
    cost M P (n^3) d n ≤ 384000000 * (n:ℝ)^10 *
      ((M:ℝ)^3/(P:ℝ)^3 + (M:ℝ)^2*(P:ℝ)^6) := by
  unfold cost
  dsimp only
  have he : 4 * (((64*M*P^3 : ℕ) : ℝ)^2) =
      16384 * ((M:ℝ)^2*(P:ℝ)^6) := by
    push_cast
    ring
  rw [he, Nat.cast_pow n 3, mul_div_assoc]
  exact scalar_cost (by positivity) (by positivity) (by exact_mod_cast hn)
    (by positivity) h₁ (by positivity) h₂

/-- Choose n above the eventual threshold with M ≤ n^d, paying only
a fixed factor for the tenth power of n. -/
theorem root_step {ε : ℝ} {d : ℕ} (hd : 0 < d) (he : 10 < (d:ℝ)*ε)
    (N M : ℕ) (hm : 1 ≤ M) :
    ∃ n : ℕ, N ≤ n ∧ M ≤ n^d ∧
      (n:ℝ)^10 ≤ ((N:ℝ)+2)^10 * (M:ℝ)^ε := by
  let x := (M:ℝ)^((d:ℝ)⁻¹)
  let n := N + ⌈x⌉₊
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have hx : 1 ≤ x := Real.one_le_rpow hm' (by positivity)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hx₁ : x ≤ (n:ℝ) := (Nat.le_ceil x).trans
    (Nat.cast_le.mpr (Nat.le_add_left _ _))
  refine ⟨n, Nat.le_add_right _ _, ?_, ?_⟩
  · have e : x^d = (M:ℝ) := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
    have le : (M:ℝ) ≤ (n:ℝ)^d := e.symm.trans_le (pow_le_pow_left₀ hx₀ hx₁ _)
    exact_mod_cast le
  · have hn' : (n:ℝ) ≤ ((N:ℝ)+2)*x := by
      unfold n
      rw [Nat.cast_add]
      have hnx := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) hx
      linarith only [hnx, hx, Nat.ceil_lt_add_one hx₀]
    refine (pow_le_pow_left₀ (by positivity) hn' 10).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold x
    rw [← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hm'
    rw [inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast he.le

/-- Uniform asymptotic Proposition 3. The point set and shift set are
arbitrary subject to the displayed coordinate and cardinality bounds. -/
theorem uniform_cubic (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ M P : ℕ, 1 ≤ P → P^3 ≤ M →
      ∀ (A : Finset Vec4) (G : Finset ℕ) (a : Vec4),
      (∀ i, (a i).natAbs.Prime) → (∀ i, P ≤ (a i).natAbs) →
      (∀ i, (a i).natAbs ≤ 2*P) →
      (∀ s : Fin 4 → Bool, Good.signed a s ≠ 0) →
      (∀ z ∈ A, ∀ i, (z i).natAbs ≤ 2*M) → G.card ≤ 64*M*P^3 →
      (((A ×ˢ G).filter fun q => C a q.1 + (q.2 : ℤ)^2 * L a q.1 = 0).card : ℝ) ≤
        K*(M:ℝ)^ε * ((M:ℝ)^3/(P:ℝ)^3 + (M:ℝ)^2*(P:ℝ)^6) := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((10:ℝ)/ε)
  have hd' : 0 < d := by
    exact_mod_cast lt_trans (by positivity : (0:ℝ) < 10/ε) hd
  have he : 10 < (d:ℝ)*ε := (div_lt_iff₀ hε).mp hd
  obtain ⟨N,hN,hU⟩ := ScaleLaws.uniform d hd'
  refine ⟨384000000 * ((N:ℝ)+2)^10, by positivity, ?_⟩
  intro M P hP hM A G a ha hlo hhi hs hz hg
  have hm := (Nat.one_le_pow 3 P hP).trans hM
  obtain ⟨n,hn,hmd,hn'⟩ := root_step hd' he N M hm
  obtain ⟨hr,hk,h₁,h₂⟩ := hU n M P hn hP hM hmd
  have hc := count A G a hP hM ha hlo hhi hs hz hg hd' hr hk
  refine (hc.trans (scaled_cost (hN.trans hn) h₁ h₂)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc 384000000]
  exact mul_le_mul_of_nonneg_left hn' (by norm_num)

end Quartic.PropThree
end


/- File QuarticMoment.lean -/
section
/-! The eighth and sixth moments on the full interval.
The final two statements have no project-specific symbols in their types. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Finset Filter MeasureTheory
namespace Quartic.Moment
open Lift

theorem subsequence (j : ℕ) (hj : 0 < j) :
    ∀ᶠ n : ℕ in atTop, I8 (n^(9*j)) ≤ (n:ℝ)^(44*j+100) := by
  filter_upwards [eventually_ge_atTop 18000000000, ScaleLaws.scales j hj,
    PrimeWeight.bound DyadicPrimes.lower j hj] with n hn hs hw
  obtain ⟨hn₀,hr,hk,ht,hb,hq,hm⟩ := hs
  have hp := Nat.one_le_pow j n hn₀
  have hx := scale n (n^j) j hn hp hj hr hk ht hb hq hm hw.1 hw.2
  rw [Nat.mul_comm 9 j, pow_mul, Nat.mul_comm 44 j, pow_add, pow_mul, mul_comm]
  simpa only [Nat.cast_pow] using hx

theorem all_eighth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
    I8 M ≤ C * (M:ℝ)^((44:ℝ)/9+ε) := all_M subsequence

/-- Full interval. The implicit constant depends only on ε. -/
theorem eighth_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      (∫ α in (0:ℝ)..1, ‖∑ x ∈ Icc 1 M,
          Complex.exp (Complex.ofReal (2 * Real.pi * α * (x:ℝ)^4) * Complex.I)‖^8)
        ≤ C * (M:ℝ)^((44:ℝ)/9+ε) := by
  obtain ⟨C,hC,h⟩ := all_eighth ε hε
  refine ⟨C,hC,fun M hM => ?_⟩
  rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact h M hM

/-- The corresponding sixth moment by Cauchy–Schwarz. -/
theorem sixth_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      (∫ α in (0:ℝ)..1, ‖∑ x ∈ Icc 1 M,
          Complex.exp (Complex.ofReal (2 * Real.pi * α * (x:ℝ)^4) * Complex.I)‖^6)
        ≤ C * (M:ℝ)^((31:ℝ)/9+ε) := by
  obtain ⟨C,hC,h⟩ := sixth_from_eighth all_eighth ε hε
  refine ⟨C,hC,fun M hM => ?_⟩
  rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact h M hM

end Quartic.Moment
end
end


/- File UniformFour.lean -/
section
/-! Uniform asymptotic version of (4). No estimate for H enters here.
The constants are independent of the dyadic interval [P, 2P]. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Filter Finset
noncomputable section
namespace Quartic.Moment
open Assembly FourierIntegral Lift

/-- Uniform reciprocal prime weight cost. The logarithm of M bounds that
of P, so the same constant works for all 32768 ≤ P ≤ M. -/
private theorem harmonic_uniform (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ M P : ℕ, 32768 ≤ P → P ≤ M →
      0 < mass P ∧ 32 / (mass P)^2 ≤ A * (M:ℝ)^δ := by
  let c := Real.log 4 / 24
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let e := δ / 2
  have he : 0 < e := half_pos hδ
  refine ⟨32 / (c * e)^2, by positivity, ?_⟩
  intro M P hp hpm
  have h1 : 1 ≤ (P:ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have h0 := zero_lt_one.trans_le h1
  have hw : c ≤ Real.log (P:ℝ) * mass P := DyadicPrimes.explicit P hp
  have hw' : 0 < mass P :=
    pos_of_mul_pos_right (hc.trans_le hw) (Real.log_nonneg h1)
  have hl : Real.log (P:ℝ) * e ≤ (M:ℝ)^e := by
    rw [← le_div_iff₀ he]
    exact (Real.log_le_log h0 (Nat.cast_le.mpr hpm)).trans
      (Real.log_le_rpow_div (Nat.cast_nonneg _) he)
  have hs : c * e ≤ (M:ℝ)^e * mass P := by
    calc
      _ ≤ Real.log (P:ℝ) * mass P * e := mul_le_mul_of_nonneg_right hw he.le
      _ = Real.log (P:ℝ) * e * mass P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hw'.le
  refine ⟨hw', ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hw'), div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ 32 * ((M:ℝ)^e * mass P)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by norm_num)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        show e * ((2:ℕ):ℝ) = δ by unfold e; push_cast; ring, mul_assoc]

private theorem tau_uniform (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ M : ℕ, 1 ≤ M →
      (maxTau (M^4) : ℝ) ≤ B * (M:ℝ)^δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (DivisorGrowth.maxTau_pow_le 4 δ hδ)
  let B : ℝ := 1 + (maxTau (N^4) : ℝ)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B, hB, ?_⟩
  intro M hm
  by_cases hl : N ≤ M
  · exact (hN M hl).trans (le_mul_of_one_le_left (by positivity) hB)
  have hle : maxTau (M^4) ≤ maxTau (N^4) := by
    unfold maxTau
    refine Finset.sup_le_iff.mpr fun n hn => ?_
    exact maxTau_bound (mem_Icc.mp hn).1
      ((mem_Icc.mp hn).2.trans (Nat.pow_le_pow_left (le_of_not_ge hl) 4))
  exact ((Nat.cast_le.mpr hle).trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_mul_of_one_le_right (zero_le_one.trans hB)
      (Real.one_le_rpow (by exact_mod_cast hm) hδ.le))

/-- Formula (4) with its quantifiers and a completely explicit lower
threshold on P. The remaining quantity H is the sum of fourth moments. -/
theorem uniform_four :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ M P : ℕ, 32768 ≤ P → P^9 ≤ M →
      I8 M ≤ K*(M:ℝ)^ε * (((M/P:ℕ):ℝ)*(M:ℝ)^4 + ((M/P:ℕ):ℝ)^2 * H M P (primes P)) := by
  intro ε hε
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA,h₁⟩ := harmonic_uniform δ hδ
  obtain ⟨B,hB,h₂⟩ := tau_uniform δ hδ
  let C := A+B
  have hC : 1 ≤ C := hB.trans (le_add_of_nonneg_left hA.le)
  have hC' := zero_lt_one.trans_le hC
  refine ⟨12*C^3, by positivity, ?_⟩
  intro M P hp hm
  have hp' : 1 ≤ P := by omega
  have hpm := (Nat.le_self_pow (by decide : 9 ≠ 0) P).trans hm
  have hm' := hp'.trans hpm
  obtain ⟨hw,hq⟩ := h₁ M P hp hpm
  let U := C * (M:ℝ)^δ
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow (by exact_mod_cast hm') hδ.le)
  have hu' := zero_lt_one.trans_le hu
  have hw' : 32/(mass P)^2 ≤ U :=
    hq.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hB))
      (by positivity))
  have ht : (maxTau (M^4) : ℝ) ≤ U :=
    (h₂ M hm').trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
      (by positivity))
  have ht₁ : 1 + (maxTau (M^4) : ℝ) ≤ 2*U := by linarith
  have ht₂ : 1 + 2*(maxTau (M^4) : ℝ) ≤ 3*U := by linarith
  have hH : 0 ≤ H M P (primes P) :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hu₃ : 12 * U^3 = 12*C^3*(M:ℝ)^ε := by
    unfold U
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show δ * ((3:ℕ):ℝ) = ε by unfold δ; push_cast; ring, mul_assoc]
  refine (equation_four (M := M) (P := primes P) hp' (filter_subset _ _) rfl hw hm).trans ?_
  rw [← hu₃]
  calc
    _ ≤ 2*U*(2*U)*(3*U)*((M/P:ℕ):ℝ)*(M:ℝ)^4 +
          U^2*U*((M/P:ℕ):ℝ)^2*H M P (primes P) := by
      unfold mass at hw'
      gcongr
    _ = 12*U^3*(((M/P:ℕ):ℝ)*(M:ℝ)^4) +
          U^3*(((M/P:ℕ):ℝ)^2*H M P (primes P)) := by ring
    _ ≤ _ := by
      rw [mul_add (12*U^3)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity))

end Quartic.Moment
end
end

#check Quartic.Moment.eighth_moment
#check Quartic.Moment.sixth_moment
#print axioms Quartic.Moment.eighth_moment
#print axioms Quartic.Moment.sixth_moment
#print axioms Quartic.Moment.uniform_four
#print axioms Quartic.PropThree.uniform_cubic
