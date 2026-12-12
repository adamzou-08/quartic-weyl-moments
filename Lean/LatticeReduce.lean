import LatticeGram
import LatticeScalar

/-! A uniform rank-three basis bound in the integer lattice. A simultaneous
upper-triangular basis change reduces all three projected entries and
preserves the potential. Testing two permutation matrices at the minimum
gives the two comparisons needed by the scalar estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Finset
namespace Quartic.LatticeReduce

def shear (k m n : ℤ) : Mat := !![1,k,n; 0,1,m; 0,0,1]
def swap01 : Mat := !![0,1,0; 1,0,0; 0,0,1]
def swap12 : Mat := !![1,0,0; 0,0,1; 0,1,0]

theorem shear_unit (k m n : ℤ) : IsUnit (shear k m n).det := by
  simp [Matrix.det_fin_three, shear]

theorem swap01_unit : IsUnit swap01.det := by
  simp [Matrix.det_fin_three, swap01]

theorem swap12_unit : IsUnit swap12.det := by
  simp [Matrix.det_fin_three, swap12]

/-- The diagonal, leading area and three triangular coordinates after shearing. -/
theorem shear_effect (B : Frame) (k m n : ℤ) :
    let M := gram B
    let N := gram (B * shear k m n)
    N 0 0 = M 0 0 ∧
    area N = area M ∧
    N 0 1 = M 0 1 + M 0 0 * k ∧
    N 0 2 = M 0 2 + M 0 1 * m + M 0 0 * n ∧
    cross N = cross M + area M * m := by
  dsimp only
  rw [gram_mul]
  simp [area, cross, Matrix.mul_apply, Fin.sum_univ_three, shear, gram_symm B 1 0]
  repeat' first | apply And.intro | ring1

structure Small (M : Mat) : Prop where
  d : |2 * M 0 1| ≤ M 0 0
  e : |2 * M 0 2| ≤ M 0 0
  f : |2 * cross M| ≤ area M

/-- Choose the three shear entries in the order k, m, n. -/
theorem make_small (B : Frame) (hd : 0 < (gram B).det) :
    ∃ W : Mat, IsUnit W.det ∧ cost (gram (B * W)) = cost (gram B) ∧
      Small (gram (B * W)) := by
  have ha := diag_pos B hd 0
  obtain ⟨k,hk⟩ := choose_integer _ (gram B 0 1) ha
  obtain ⟨m,hm⟩ := choose_integer _ (cross (gram B)) (area_pos B hd)
  obtain ⟨n,hn⟩ := choose_integer _ (gram B 0 2 + gram B 0 1 * m) ha
  obtain ⟨h00,hA,h01,h02,hf⟩ := shear_effect B k m n
  refine ⟨shear k m n, shear_unit k m n, ?_, ⟨?_, ?_, ?_⟩⟩
  · unfold cost
    rw [h00,hA]
  · rw [h01,h00]
    exact hk
  · rw [h02,h00]
    exact hn
  · rw [hf,hA]
    exact hm

theorem swap01_cost (B : Frame) :
    cost (gram (B*swap01)) = gram B 1 1 * area (gram B) := by
  rw [gram_mul]
  simp [cost, area, Matrix.mul_apply, Fin.sum_univ_three, swap01, gram_symm B 1 0]
  left
  ring

theorem swap12_cost (B : Frame) :
    cost (gram (B*swap12)) = gram B 0 0 * (gram B 0 0 * gram B 2 2 - gram B 0 2 ^ 2) := by
  rw [gram_mul]
  simp [cost, area, Matrix.mul_apply, Fin.sum_univ_three, swap12]

theorem product_bound (B : Frame) (hd : 0 < (gram B).det)
    (hm : minimal B) (hs : Small (gram B)) :
    (∏ j, ∑ i, (B i j)^2) ≤ 8 * (gram B).det := by
  have hh := hm swap01 swap01_unit
  rw [swap01_cost] at hh
  have hj := hm swap12 swap12_unit
  rw [swap12_cost] at hj
  have ha := diag_pos B hd 0
  have hA := area_pos B hd
  have hab : gram B 0 0 ≤ gram B 1 1 := le_of_mul_le_mul_right hh hA
  have hAC : area (gram B) ≤ gram B 0 0 * gram B 2 2 - gram B 0 2 ^ 2 :=
    le_of_mul_le_mul_left hj ha
  rw [Fin.prod_univ_three, ← gram_diag, ← gram_diag, ← gram_diag]
  exact scalar (gram B 0 0) (gram B 1 1) (gram B 2 2) (gram B 0 1)
    (gram B 0 2) (gram B 1 2) _ ha hA hd (det_identity B) hab hAC hs.d hs.e hs.f

/-- An integral basis change, invertible over the integers, with a uniform
product of squared lengths. The determinant hypothesis is the only input. -/
theorem reduce (B : Matrix (Fin 4) (Fin 3) ℤ) (hd : 0 < (Bᵀ * B).det) :
    ∃ U U' : Matrix (Fin 3) (Fin 3) ℤ, U * U' = 1 ∧ U' * U = 1 ∧
      (∏ j, ∑ i, ((B * U) i j)^2) ≤ 8 * (Bᵀ * B).det := by
  obtain ⟨V,hV,hmin⟩ := choose_min B
  have h1 : 0 < (gram (B*V)).det := by rw [gram_det B V hV]; exact hd
  obtain ⟨W,hW,he,hs⟩ := make_small _ h1
  have h2 : 0 < (gram (B*V*W)).det := by rw [gram_det _ W hW]; exact h1
  have hp := product_bound _ h2 (stay_min _ _ hW hmin he) hs
  have hU : IsUnit (V*W).det := by rw [Matrix.det_mul]; exact hV.mul hW
  refine ⟨V*W, (V*W)⁻¹, Matrix.mul_nonsing_inv _ hU, Matrix.nonsing_inv_mul _ hU, ?_⟩
  rw [gram_det _ W hW, gram_det _ V hV, Matrix.mul_assoc] at hp
  exact hp

end Quartic.LatticeReduce

