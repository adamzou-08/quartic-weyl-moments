import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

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
