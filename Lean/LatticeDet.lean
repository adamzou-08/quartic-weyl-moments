import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Group.Int.Units

/-! Gram determinant of a primitive integral hyperplane basis. -/

set_option autoImplicit false
open scoped Matrix

namespace Quartic.LatticeDet

/-- The squared covolume of the integer basis B is the squared length of h.
The only identities needed are h·u = 1, hᵀB = 0 and NB = 1. -/
theorem gram_det (h : Fin 4 → ℤ) (B : Matrix (Fin 4) (Fin 3) ℤ)
    (N : Matrix (Fin 3) (Fin 4) ℤ) (u : Fin 4 → ℤ)
    (hu : ∑ i, h i * u i = 1) (hb : ∀ j, ∑ i, h i * B i j = 0)
    (hn : N * B = 1) : (Bᵀ * B).det = ∑ i, (h i) ^ 2 := by
  let rows (D : Matrix (Fin 3) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of (Fin.cons h (fun j => D j))
  let cols (x : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
    (Matrix.of (Fin.cons x (fun j => Bᵀ j)))ᵀ
  -- The first row of the product is (h·x, 0, 0, 0). Its complementary
  -- minor is DB, so a first-row expansion works for any D and x.
  have product (D : Matrix (Fin 3) (Fin 4) ℤ) (x : Fin 4 → ℤ) :
      (rows D).det * (cols x).det = (∑ i, h i * x i) * (D * B).det := by
    let A := rows D * cols x
    have h₀ : A 0 0 = ∑ i, h i * x i := by
      simp only [A, Matrix.mul_apply, rows, cols, Matrix.transpose_apply, Matrix.of_apply,
        Fin.cons_zero]
    have hz (j : Fin 3) : A 0 j.succ = 0 := by
      simpa only [A, Matrix.mul_apply, rows, cols, Matrix.transpose_apply, Matrix.of_apply,
        Fin.cons_zero, Fin.cons_succ] using hb j
    have hm : A.submatrix Fin.succ Fin.succ = D * B := by
      ext i j
      simp only [A, Matrix.submatrix_apply, Matrix.mul_apply, rows, cols,
        Matrix.transpose_apply, Matrix.of_apply, Fin.cons_succ]
    rw [← Matrix.det_mul]
    change A.det = _
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, h₀, Fin.succAbove_zero, hm, hz,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  -- The two completion determinants are integer units with product one.
  have units := product N u
  rw [hu, hn, Matrix.det_one, mul_one] at units
  have same := Int.eq_of_mul_eq_one units
  have gram := product Bᵀ u
  have ht : rows Bᵀ = (cols h)ᵀ := rfl
  rw [ht, Matrix.det_transpose, hu, one_mul] at gram
  have norm := product N h
  rw [hn, Matrix.det_one, mul_one] at norm
  rw [← gram, ← same, mul_comm, norm]
  simp only [sq]

end Quartic.LatticeDet
