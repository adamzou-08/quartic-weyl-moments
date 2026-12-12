import Primitive
import LatticeBase
import LatticeDet
import LatticeReduce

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
