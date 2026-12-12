import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

