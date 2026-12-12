import CubicBound
import EquationFour
import MomentDef
import H_upper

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
