import Layer
import BoxCost
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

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
