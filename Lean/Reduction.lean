import Chart
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Reduction of an integral coordinate matrix for a cubic restricted to a
rank-three lattice. A left inverse over the integers survives reduction. -/

set_option autoImplicit false

namespace Quartic.Reduction

abbrev Triple (F : Type) := Fin 3 → F

def unpack (x : Grid.Vec) : Fin 3 → ℤ := ![x.1, x.2.1, x.2.2]

def red (r : ℕ) (x : Grid.Vec) : Fin 3 → ZMod r :=
  fun i => (unpack x i : ZMod r)

def basis (B : Matrix (Fin 4) (Fin 3) ℤ) (x : Grid.Vec) : Four.Vec4 :=
  B.mulVec (unpack x)

def basisMod (B : Matrix (Fin 4) (Fin 3) ℤ) (r : ℕ) [Fact r.Prime] :
    (Fin 3 → ZMod r) →ₗ[ZMod r] (Fin 4 → ZMod r) :=
  (B.map (Int.castRingHom (ZMod r))).mulVecLin

theorem red_sub (r : ℕ) (x y : Grid.Vec) :
    red r (x - y) = red r x - red r y := by
  funext i
  fin_cases i <;> exact Int.cast_sub _ _

/-- Evaluating the cubic before or after reduction gives the same value. -/
theorem reduce_cubic (a : Four.Vec4) (B : Matrix (Fin 4) (Fin 3) ℤ)
    (r : ℕ) [Fact r.Prime] (x : Grid.Vec) :
    (Four.restricted a (basis B) x : ZMod r) =
      ∑ i, (a i : ZMod r) * (basisMod B r (red r x) i) ^ 3 := by
  have h (i : Fin 4) : (basis B x i : ZMod r) = basisMod B r (red r x) i :=
    RingHom.map_mulVec (Int.castRingHom (ZMod r)) B (unpack x) i
  simp only [Four.restricted, Four.C, Int.cast_sum, Int.cast_mul, Int.cast_pow, h]

/-- The integer left inverse is enough for injectivity at every prime. -/
theorem injective (B : Matrix (Fin 4) (Fin 3) ℤ) (N : Matrix (Fin 3) (Fin 4) ℤ)
    (h : N * B = 1) (r : ℕ) [Fact r.Prime] : Function.Injective (basisMod B r) := by
  let f := Int.castRingHom (ZMod r)
  have left : Function.LeftInverse (N.map f).mulVec (basisMod B r) := by
    intro x
    change (N.map f).mulVec ((B.map f).mulVec x) = x
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f),
      Matrix.one_mulVec]
  exact left.injective

/-- If the integral columns lie in the kernel of the linear form, so does
the entire image of the reduced matrix. -/
theorem linear (a : Four.Vec4) (B : Matrix (Fin 4) (Fin 3) ℤ)
    (h : ∀ j, ∑ i, (a i) ^ 3 * B i j = 0)
    (r : ℕ) [Fact r.Prime] (x : Fin 3 → ZMod r) :
    ∑ i, (a i : ZMod r) ^ 3 * basisMod B r x i = 0 := by
  have hc (j : Fin 3) : ∑ i, (a i : ZMod r) ^ 3 * (B i j : ZMod r) = 0 := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_zero] using
      congrArg (fun t : ℤ => (t : ZMod r)) (h j)
  simp only [basisMod, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hc, zero_mul]

end Quartic.Reduction
