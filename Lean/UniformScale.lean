import ScaleLaws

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

