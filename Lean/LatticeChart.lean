import LatticeWidth
import LatticeSize
import Reduction

/-! From a reduced integral basis to a single set of three widths and a
possibly different centre for every value of the linear form. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Finset
namespace Quartic.LatticeChart

def pack (x : Fin 3 → ℤ) : Grid.Vec := (x 0, x 1, x 2)

theorem unpack_pack (x : Fin 3 → ℤ) : Reduction.unpack (pack x) = x := by
  funext i
  fin_cases i <;> rfl

/-- One representative for each nonempty layer. Empty layers impose no
condition and may use the zero vector. -/
theorem representatives (a : Four.Vec4) (A : Finset Four.Vec4) :
    ∃ ref : ℤ → Four.Vec4, ∀ z ∈ A, ref (Four.L a z) ∈ A ∧
      Four.L a (ref (Four.L a z)) = Four.L a z := by
  have ex (t : ℤ) : ∃ w : Four.Vec4, (∃ z ∈ A, Four.L a z = t) →
      w ∈ A ∧ Four.L a w = t := by
    by_cases he : ∃ z ∈ A, Four.L a z = t
    · obtain ⟨z,hz⟩ := he
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (he h).elim⟩
  choose ref h using ex
  exact ⟨ref, fun z hz => h _ ⟨z,hz,rfl⟩⟩

/-- The squared length of a difference within the original box. -/
theorem lengthDiff {M : ℕ} {z w : Four.Vec4}
    (hz : ∀ i, (z i).natAbs ≤ 2*M) (hw : ∀ i, (w i).natAbs ≤ 2*M) :
    (∑ i, ((z - w) i)^2) ≤ 64*(M : ℤ)^2 := by
  calc
    _ ≤ ∑ _i : Fin 4, (4*(M : ℤ))^2 := by
      apply sum_le_sum
      intro i _
      have hd : ((z - w) i).natAbs ≤ 4*M := by
        rw [Pi.sub_apply, sub_eq_add_neg]
        apply (Int.natAbs_add_le _ _).trans
        rw [Int.natAbs_neg]
        exact (Nat.add_le_add (hz i) (hw i)).trans_eq (by ring)
      rw [← Int.natAbs_pow_two]
      exact_mod_cast Nat.pow_le_pow_left hd 2
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_cast; ring

/-- Convert the integer Gram determinant constraints to the natural-number
input of the joint width bound. -/
theorem box {M P : ℕ} (B : Matrix (Fin 4) (Fin 3) ℤ)
    (hP : 1 ≤ P) (hM : P^3 ≤ M)
    (hlo : (P:ℤ)^6 ≤ (Bᵀ*B).det) (hhi : (Bᵀ*B).det ≤ 256*(P:ℤ)^6)
    (hprod : (∏ j, ∑ i, (B i j)^2) ≤ 8 * (Bᵀ*B).det) :
    ∃ W : Fin 3 → ℕ, (∀ j, 1 ≤ W j ∧ W j ≤ 64*M*P^3) ∧
      (∀ x : Fin 3 → ℤ, (∑ i, (B.mulVec x i)^2) ≤ 64*(M:ℤ)^2 →
        ∀ j, 2*(x j).natAbs ≤ W j) ∧ (∏ j, W j)*P^3 ≤ 1000000*M^3 := by
  let d : Fin 3 → ℕ := fun j => (LatticeWidth.lenSq B j).toNat
  have hd (j : Fin 3) : (d j : ℤ) = LatticeWidth.lenSq B j :=
    Int.toNat_of_nonneg (sum_nonneg fun i _ => sq_nonneg _)
  have hc : ((∏ j, d j : ℕ) : ℤ) = ∏ j, LatticeWidth.lenSq B j := by
    rw [Nat.cast_prod]
    exact prod_congr rfl (fun j _ => hd j)
  have hlo' : P^6 ≤ ∏ j, d j := by
    have h := hlo.trans (LatticeWidth.gram B)
    rw [← hc] at h
    exact_mod_cast h
  have hhi' : (∏ j, d j) ≤ 2048*P^6 := by
    have h : (∏ j, LatticeWidth.lenSq B j) ≤ 2048*(P:ℤ)^6 := by
      refine hprod.trans ?_
      exact (mul_le_mul_of_nonneg_left hhi (by decide : (0 : ℤ) ≤ 8)).trans_eq (by ring)
    rw [← hc] at h
    exact_mod_cast h
  have hp : 0 < (P:ℤ)^6 := by exact_mod_cast Nat.one_le_pow 6 P hP
  have hpos (j : Fin 3) : 1 ≤ d j := by
    have hg : 0 < ∏ j, d j := (Nat.one_le_pow 6 P hP).trans hlo'
    exact Nat.pos_of_ne_zero (fun h => hg.ne' (prod_eq_zero (mem_univ j) h))
  obtain ⟨W,hW,hw,hvol⟩ := LatticeReduce.widths M P d hM hP hpos hlo' hhi'
  refine ⟨W,hW,?_,hvol⟩
  intro x hx j
  apply hw j
  rw [hd]
  refine (LatticeWidth.bound B (hp.trans_le hlo) hprod x j).trans ?_
  exact (mul_le_mul_of_nonneg_left hx (by decide : (0 : ℤ) ≤ 8)).trans_eq (by ring)

theorem chart (a u : Four.Vec4) (A : Finset Four.Vec4) (M P : ℕ)
    (B : Matrix (Fin 4) (Fin 3) ℤ) (N : Matrix (Fin 3) (Fin 4) ℤ)
    (hP : 1 ≤ P) (hM : P^3 ≤ M) (hz : ∀ z ∈ A, ∀ i, (z i).natAbs ≤ 2*M)
    (hrep : ∀ z : Four.Vec4, B.mulVec (N.mulVec z) + Four.L a z • u = z)
    (hlo : (P:ℤ)^6 ≤ (Bᵀ*B).det) (hhi : (Bᵀ*B).det ≤ 256*(P:ℤ)^6)
    (hprod : (∏ j, ∑ i, (B i j)^2) ≤ 8 * (Bᵀ*B).det) :
    ∃ (coord : Four.Vec4 → Grid.Vec) (center : ℤ → Grid.Vec) (X Y Z : ℕ),
      1 ≤ X ∧ 1 ≤ Y ∧ 1 ≤ Z ∧
      X ≤ 64*M*P^3 ∧ Y ≤ 64*M*P^3 ∧ Z ≤ 64*M*P^3 ∧
      (X*Y*Z)*P^3 ≤ 1000000*M^3 ∧
      (∀ z ∈ A, ∀ i, z i = Four.L a z * u i + Reduction.basis B (coord z) i) ∧
      (∀ z ∈ A, 2*((coord z).1 - (center (Four.L a z)).1).natAbs ≤ X ∧
        2*((coord z).2.1 - (center (Four.L a z)).2.1).natAbs ≤ Y ∧
        2*((coord z).2.2 - (center (Four.L a z)).2.2).natAbs ≤ Z) := by
  obtain ⟨ref,href⟩ := representatives a A
  obtain ⟨W,hW,hw,hvol⟩ := box B hP hM hlo hhi hprod
  rw [Fin.prod_univ_three] at hvol
  let coord : Four.Vec4 → Grid.Vec := fun z => pack (N.mulVec z)
  refine ⟨coord, fun t => coord (ref t), W 0, W 1, W 2, (hW 0).1, (hW 1).1, (hW 2).1,
    (hW 0).2, (hW 1).2, (hW 2).2, hvol, ?_, ?_⟩
  · intro z _ i
    simp only [coord, Reduction.basis, unpack_pack]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm] using (congrFun (hrep z) i).symm
  · intro z h
    let w := ref (Four.L a z)
    have hwA : w ∈ A := (href z h).1
    have hL : Four.L a w = Four.L a z := (href z h).2
    have eq : B.mulVec (N.mulVec z - N.mulVec w) = z - w := by
      rw [Matrix.mulVec_sub]
      have h₁ := hrep z
      have h₂ := hrep w
      rw [hL] at h₂
      exact (add_sub_add_right_eq_sub _ _ (Four.L a z • u)).symm.trans
        (congrArg₂ (· - ·) h₁ h₂)
    have hlen : (∑ i, (B.mulVec (N.mulVec z - N.mulVec w) i)^2) ≤ 64*(M:ℤ)^2 := by
      rw [eq]
      exact lengthDiff (hz z h) (hz w hwA)
    exact ⟨hw _ hlen 0, hw _ hlen 1, hw _ hlen 2⟩

end Quartic.LatticeChart
