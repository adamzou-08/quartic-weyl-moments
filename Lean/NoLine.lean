import Secant
import Pivot
import Split
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! A direct argument over the base field, without an algebraic closure.
The four evaluations at u, v, u+v, u-v suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset
namespace Quartic.NoLine
open Secant
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem mixed (a b c d x y z w : F) (h6 : (6:F) ≠ 0)
    (u : a+c*x^3+d*y^3=0) (v : b+c*z^3+d*w^3=0)
    (plus : a+b+c*(x+z)^3+d*(y+w)^3=0)
    (minus : a-b+c*(x-z)^3+d*(y-w)^3=0) :
    c*x^2*z+d*y^2*w=0 ∧ c*x*z^2+d*y*w^2=0 := by
  constructor
  · apply mul_left_cancel₀ h6
    linear_combination plus - minus - 2*v
  · apply mul_left_cancel₀ h6
    linear_combination plus + minus - 2*u

theorem reorder (s : Equiv.Perm (Fin 4)) (z : Fin 4 → F) :
    ∑ i, z i = z (s 0) + z (s 1) + z (s 2) + z (s 3) := by
  rw [← Equiv.sum_comp s z]
  exact Fin.sum_univ_four _

theorem off (dim : Module.finrank F V = 3)
    (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F))
    (h6 : (6:F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    (avoid : ∀ s : Equiv.Perm (Fin 4), ¬ ((a (s 0)^8 = a (s 2)^8 ∧ a (s 1)^8 = a (s 3)^8) ∨
      (a (s 0)^8 = a (s 3)^8 ∧ a (s 1)^8 = a (s 2)^8)))
    (inj : Function.Injective B) (lin : ∀ x, ∑ i, a i^3 * B x i = 0)
    (l : Module.Dual F V) (hl : l ≠ 0) :
    ∃ x, l x = 0 ∧ cubic a B x ≠ 0 := by
  by_contra! on
  obtain ⟨s,u,v,hu,hv,u₀,u₁,v₀,v₁⟩ := Pivot.pivot dim B inj l hl
  have L1 := lin u
  have L2 := lin v
  have C1 := on u hu
  have C2 := on v hv
  have Cp := on (u+v) (by rw [map_add, hu, hv, add_zero])
  have Cm := on (u-v) (by rw [map_sub, hu, hv, sub_zero])
  unfold cubic at C1 C2 Cp Cm
  rw [reorder s] at L1 L2 C1 C2 Cp Cm
  simp [u₀,u₁,v₀,v₁] at L1 L2 C1 C2 Cp Cm
  have hminus : a (s 0)-a (s 1)+a (s 2)*(B u (s 2)-B v (s 2))^3+
      a (s 3)*(B u (s 3)-B v (s 3))^3=0 := by
    linear_combination Cm
  obtain ⟨m₁,m₂⟩ := mixed (a (s 0)) (a (s 1)) (a (s 2)) (a (s 3))
    (B u (s 2)) (B u (s 3)) (B v (s 2)) (B v (s 3)) h6 C1 C2 Cp hminus
  exact avoid s (Split.split _ _ _ _ _ _ _ _ (ha (s 0)) (ha (s 1)) (ha (s 2))
    (ha (s 3)) L1 L2 C1 C2 m₁ m₂)

end Quartic.NoLine
