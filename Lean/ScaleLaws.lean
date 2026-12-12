import DivisorGrowth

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

