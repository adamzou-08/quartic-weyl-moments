import ConcretePlane
import LatticeTransport
import LatticeChart
import TupleInject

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
