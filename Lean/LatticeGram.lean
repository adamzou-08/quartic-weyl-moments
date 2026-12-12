import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Integral Gram matrices for three columns, and the integral potential
used to select a basis. All determinants and dot products are over ℤ. -/
set_option autoImplicit false
open Matrix Finset
namespace Quartic.LatticeReduce

abbrev Frame := Matrix (Fin 4) (Fin 3) ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def gram (B : Frame) : Mat := Bᵀ * B
def area (M : Mat) : ℤ := M 0 0 * M 1 1 - M 0 1 ^ 2
def cross (M : Mat) : ℤ := M 0 0 * M 1 2 - M 0 1 * M 0 2
def cost (M : Mat) : ℤ := M 0 0 * area M

theorem gram_symm (B : Frame) (i j : Fin 3) : gram B i j = gram B j i := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem gram_diag (B : Frame) (j : Fin 3) :
    gram B j j = ∑ i, (B i j)^2 := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem gram_mul (B : Frame) (U : Mat) : gram (B * U) = Uᵀ * gram B * U := by
  simp only [gram, Matrix.transpose_mul, Matrix.mul_assoc]

theorem gram_det (B : Frame) (U : Mat) (h : IsUnit U.det) :
    (gram (B * U)).det = (gram B).det := by
  rw [gram_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases Int.isUnit_iff.mp h with e | e <;> rw [e] <;> ring

theorem det_identity (B : Frame) :
    gram B 0 0 * (gram B).det =
    area (gram B) * (gram B 0 0 * gram B 2 2 - gram B 0 2 ^ 2) - cross (gram B)^2 := by
  rw [Matrix.det_fin_three, gram_symm B 2 1, gram_symm B 1 0, gram_symm B 2 0]
  unfold area cross
  ring

theorem area_nonneg (B : Frame) : 0 ≤ area (gram B) := by
  unfold area
  rw [gram_diag, gram_diag]
  exact sub_nonneg.mpr (sum_mul_sq_le_sq_mul_sq univ (fun i => B i 0) (fun i => B i 1))

theorem diag_nonneg (B : Frame) (j : Fin 3) : 0 ≤ gram B j j := by
  rw [gram_diag]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem diag_pos (B : Frame) (h : 0 < (gram B).det) (j : Fin 3) :
    0 < gram B j j := by
  refine lt_of_le_of_ne (diag_nonneg B j) ?_
  intro e
  rw [gram_diag] at e
  have hv : ∀ i, B i j = 0 := by
    intro i
    have h0 := (sum_eq_zero_iff_of_nonneg (f := fun k => (B k j)^2)
      (fun _ _ => sq_nonneg _)).mp e.symm i (mem_univ i)
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h0
  exact h.ne' (Matrix.det_eq_zero_of_row_eq_zero j (fun k => by
    simp [gram, Matrix.mul_apply, hv]))

theorem area_pos (B : Frame) (h : 0 < (gram B).det) : 0 < area (gram B) := by
  refine lt_of_le_of_ne (area_nonneg B) ?_
  intro e
  have ht := mul_pos (diag_pos B h 0) h
  rw [det_identity, ← e, zero_mul] at ht
  exact (not_lt_of_ge (sub_nonpos.mpr (sq_nonneg _))) ht

def minimal (B : Frame) : Prop :=
  ∀ U : Mat, IsUnit U.det → cost (gram B) ≤ cost (gram (B*U))

/-- Minimizing over integer unimodular changes is legitimate because the
potential is nonnegative and integer valued. -/
theorem choose_min (B : Frame) : ∃ U : Mat, IsUnit U.det ∧ minimal (B*U) := by
  let P := fun z : ℤ => ∃ U : Mat, IsUnit U.det ∧ cost (gram (B*U)) = z
  have h0 : ∃ b : ℤ, ∀ z, P z → b ≤ z := by
    refine ⟨0, ?_⟩
    rintro _ ⟨U, _, rfl⟩
    exact mul_nonneg (diag_nonneg _ 0) (area_nonneg _)
  have h1 : ∃ z, P z := ⟨_, 1, by simp, rfl⟩
  obtain ⟨_, ⟨U, hu, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := P) h0 h1
  refine ⟨U, hu, ?_⟩
  intro W hw
  apply hmin
  exact ⟨U*W, by rw [Matrix.det_mul]; exact hu.mul hw, by rw [Matrix.mul_assoc]⟩

theorem stay_min (B : Frame) (U : Mat) (hu : IsUnit U.det)
    (hm : minimal B) (he : cost (gram (B*U)) = cost (gram B)) : minimal (B*U) := by
  intro V hv
  rw [he, Matrix.mul_assoc]
  exact hm (U*V) (by rw [Matrix.det_mul]; exact hu.mul hv)

/-- Ties at half the modulus may be resolved on either side. -/
theorem choose_integer (m w : ℤ) (hm : 0 < m) : ∃ k : ℤ, |2 * (w + m*k)| ≤ m := by
  have h := Int.emod_add_mul_ediv w m
  have h0 := Int.emod_nonneg w hm.ne'
  have h1 := Int.emod_lt_of_pos w hm
  by_cases h2 : 2*(w%m) ≤ m
  · refine ⟨-(w/m), ?_⟩
    rw [mul_neg, abs_le]
    omega
  · refine ⟨-(w/m)-1, ?_⟩
    rw [mul_sub, mul_neg, mul_one, abs_le]
    omega

end Quartic.LatticeReduce

