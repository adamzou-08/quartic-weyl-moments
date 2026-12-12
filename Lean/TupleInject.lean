import Chart
import Coeff
import TupleWeight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Injection of a fixed ordered prime tuple into the enlarged
four-variable cubic count. The parity condition is discarded only after
the original ordered inputs are seen to be recoverable. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Finset
namespace Quartic.Tuple
open FourthDiff

/-- Positive integral coordinates of size at most 2M. -/
def box (M : ℕ) : Finset Four.Vec4 :=
  Fintype.piFinset fun _ => Icc (1:ℤ) (2 * (M:ℤ))

theorem box_bound (M : ℕ) : ∀ z ∈ box M, ∀ i, (z i).natAbs ≤ 2*M := by
  intro z hz i
  have h := mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
  omega

def midpoint (h x : ℕ) : ℤ := 2*(x:ℤ) + h

theorem midpoint_mem {h x M : ℕ} (hx : x ∈ Icc 1 (M - h)) :
    midpoint h x ∈ Icc (1:ℤ) (2*(M:ℤ)) := by
  rw [mem_Icc] at hx ⊢
  unfold midpoint
  omega

theorem midpoint_inj (h : ℕ) : Function.Injective (midpoint h) := by
  intro x y e
  unfold midpoint at e
  omega

abbrev QuadInput := (ℕ × ℕ) × (ℕ × ℕ)

def positions (p : QuadInput) (g : ℕ) (x : QuadInput) : Four.Vec4 :=
  ![midpoint (g*p.1.1) x.1.1, midpoint (g*p.1.2) x.1.2,
    midpoint (g*p.2.1) x.2.1, midpoint (g*p.2.2) x.2.2]

theorem positions_injective (p : QuadInput) (g : ℕ) : Function.Injective (positions p g) := by
  intro x y e
  exact Prod.ext
    (Prod.ext (midpoint_inj (g*p.1.1) (congrFun e 0)) (midpoint_inj (g*p.1.2) (congrFun e 1)))
    (Prod.ext (midpoint_inj (g*p.2.1) (congrFun e 2)) (midpoint_inj (g*p.2.2) (congrFun e 3)))

theorem shifted_quartic (g p x : ℕ) :
    2*Q (g*p) x = (g:ℤ)*((p:ℤ)*(midpoint (g*p) x)^3 +
      (g:ℤ)^2*((p:ℤ)^3*midpoint (g*p) x)) := by
  simp only [Q, fourth, midpoint, Nat.cast_add, Nat.cast_mul]
  ring

theorem cubic_equation {g : ℕ} (hg : 1 ≤ g) (p x : QuadInput)
    (hx : Q (g*p.1.1) x.1.1 + Q (g*p.1.2) x.1.2 =
          Q (g*p.2.1) x.2.1 + Q (g*p.2.2) x.2.2) :
    Four.C (coeff p) (positions p g x) +
      (g:ℤ)^2 * Four.L (coeff p) (positions p g x) = 0 := by
  apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega)
  calc
    _ = 2 * (Q (g*p.1.1) x.1.1 + Q (g*p.1.2) x.1.2) -
        2 * (Q (g*p.2.1) x.2.1 + Q (g*p.2.2) x.2.2) := by
      rw [mul_add (2:ℤ), mul_add (2:ℤ), shifted_quartic, shifted_quartic,
        shifted_quartic, shifted_quartic]
      simp [Four.C, Four.L, Fin.sum_univ_four, coeff, positions]
      ring
    _ = _ := by rw [hx, sub_self, mul_zero]

/-- Each g is retained. For a given g we use the injection x ↦ 2x+gp;
the target set has no parity condition and no original endpoint condition. -/
theorem weight_le (M : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) (G : Finset ℕ)
    (hg : ∀ g ∈ G, 1 ≤ g) :
    (∑ g ∈ G, weight M p g) ≤
      (((box M ×ˢ G).filter fun q =>
        Four.C (coeff p) q.1 + (q.2:ℤ)^2 * Four.L (coeff p) q.1 = 0).card) := by
  rw [card_filter, sum_product_right]
  apply sum_le_sum
  intro g h
  rw [← card_filter]
  unfold weight
  refine card_le_card_of_injOn (positions p g) ?_ (positions_injective p g).injOn
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := mem_product.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hl
  obtain ⟨h₃,h₄⟩ := mem_product.mp hr
  refine mem_filter.mpr ⟨?_, cubic_equation (hg g h) p x he⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  fin_cases i
  · exact midpoint_mem h₁
  · exact midpoint_mem h₂
  · exact midpoint_mem h₃
  · exact midpoint_mem h₄

end Quartic.Tuple
