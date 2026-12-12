import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Width of the coordinate intervals for an integral rank-three basis.
The Gram estimate is proved by an explicit sum of squares, including
singular replacement matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Finset
namespace Quartic.LatticeWidth

abbrev BasisMatrix := Matrix (Fin 4) (Fin 3) ℤ

def lenSq (B : BasisMatrix) (j : Fin 3) := ∑ i, (B i j)^2

/-- Gram determinant bound with no assumption on rank. -/
theorem gram (B : BasisMatrix) : (Bᵀ * B).det ≤ ∏ j, lenSq B j := by
  let G := Bᵀ * B
  have pair (j k : Fin 3) : G j k = ∑ i, B i j * B i k := by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
  have sym (j k : Fin 3) : G j k = G k j := by
    rw [pair, pair]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have diag (j : Fin 3) : lenSq B j = G j j := by
    simp only [lenSq, pair, sq]
  have hp : 0 ≤ G 2 2 := by
    rw [← diag]
    exact sum_nonneg fun i _ => sq_nonneg _
  have hs : 0 ≤ G 0 0 * (G 1 2)^2 - 2 * G 0 1 * G 1 2 * G 0 2 +
      G 1 1 * (G 0 2)^2 := by
    calc
      0 ≤ ∑ i, (B i 0 * G 1 2 - B i 1 * G 0 2)^2 :=
        sum_nonneg fun i _ => sq_nonneg _
      _ = _ := by
        rw [pair 0 0, pair 0 1, pair 1 1]
        simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
  change G.det ≤ _
  rw [det_fin_three, sym 2 1, sym 1 0, sym 2 0, Fin.prod_univ_three, diag, diag, diag]
  apply sub_nonneg.mp
  calc
    0 ≤ (G 0 0 * (G 1 2)^2 - 2 * G 0 1 * G 1 2 * G 0 2 +
        G 1 1 * (G 0 2)^2) + G 2 2 * (G 0 1)^2 :=
      add_nonneg hs (mul_nonneg hp (sq_nonneg _))
    _ = _ := by ring

/-- Replacing column j by Bx multiplies the Gram determinant by x_j². -/
theorem replacement (B : BasisMatrix) (x : Fin 3 → ℤ) (j : Fin 3) :
    ((B.updateCol j (B.mulVec x))ᵀ * (B.updateCol j (B.mulVec x))).det =
      (x j)^2 * (Bᵀ * B).det := by
  let M := (1 : Matrix (Fin 3) (Fin 3) ℤ).updateCol j x
  have hM : M.det = x j := by
    simpa [M, Matrix.one_apply] using
      (Matrix.det_updateCol_sum (1 : Matrix (Fin 3) (Fin 3) ℤ) j x)
  have hu : B.updateCol j (B.mulVec x) = B * M := by
    rw [show M = _ from rfl, Matrix.mul_updateCol, Matrix.mul_one]
  rw [hu, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B M,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM]
  ring

/-- The product of column lengths squared changes only in column j.
Multiplying through avoids division even if one of the columns vanishes. -/
theorem replacementProduct (B : BasisMatrix) (z : Fin 4 → ℤ) (j : Fin 3) :
    (∏ k, lenSq (B.updateCol j z) k) * lenSq B j =
      (∑ i, (z i)^2) * ∏ k, lenSq B k := by
  have he : ∏ k ∈ univ.erase j, lenSq (B.updateCol j z) k =
      ∏ k ∈ univ.erase j, lenSq B k := by
    refine prod_congr rfl fun k hk => ?_
    simp only [lenSq, Matrix.updateCol_ne (mem_erase.mp hk).1]
  have hj : lenSq (B.updateCol j z) j = ∑ i, (z i)^2 := by
    simp only [lenSq, Matrix.updateCol_self]
  rw [← mul_prod_erase univ (lenSq (B.updateCol j z)) (mem_univ j),
      ← mul_prod_erase univ (lenSq B) (mem_univ j), he, hj]
  ring

theorem bound (B : Matrix (Fin 4) (Fin 3) ℤ) (hd : 0 < (Bᵀ*B).det)
    (hprod : (∏ j, ∑ i, (B i j)^2) ≤ 8 * (Bᵀ*B).det)
    (x : Fin 3 → ℤ) (j : Fin 3) :
    (x j)^2 * (∑ i, (B i j)^2) ≤ 8 * (∑ i, (B.mulVec x i)^2) := by
  have hj : 0 ≤ lenSq B j := sum_nonneg fun _ _ => sq_nonneg _
  have hz : 0 ≤ ∑ i, (B.mulVec x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  change (x j)^2 * lenSq B j ≤ _
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = ((B.updateCol j (B.mulVec x))ᵀ * (B.updateCol j (B.mulVec x))).det *
        lenSq B j := by rw [replacement]; ring
    _ ≤ (∏ k, lenSq (B.updateCol j (B.mulVec x)) k) * lenSq B j :=
      mul_le_mul_of_nonneg_right (gram _) hj
    _ = (∑ i, (B.mulVec x i)^2) * ∏ k, lenSq B k := replacementProduct _ _ _
    _ ≤ (∑ i, (B.mulVec x i)^2) * (8 * (Bᵀ*B).det) :=
      mul_le_mul_of_nonneg_left hprod hz
    _ = _ := by ring

end Quartic.LatticeWidth
