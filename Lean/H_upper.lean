import TupleCount
import Exceptional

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
