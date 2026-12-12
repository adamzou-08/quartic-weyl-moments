import UniformScale
import CubicBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
