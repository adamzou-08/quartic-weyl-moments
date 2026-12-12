import Gram
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity

/-! Positive kernels obtained from projective incidence data.
The two counting identities and point/line bounds are explicit inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset
noncomputable section
namespace Quartic.Kernel
variable {α β γ ι : Type*}

def eqK [DecidableEq β] (f : α → β) : K α := fun x y => if f x = f y then 1 else 0

theorem eqGram [Fintype β] [DecidableEq β] (f : α → β) : Gram (eqK f) := by
  let w (i : β) (x : α) : ℝ := if f x = i then 1 else 0
  convert Gram.sum univ (fun i => fun x y => w i x * w i y)
    (fun i _ => Gram.atom (w i)) using 1
  funext x y
  simp [eqK,w,Finset.sum_apply,eq_comm]

def plane [DecidableEq β] (r : ℝ) (f : α → β) : K α :=
  fun x y => r * eqK f x y - 1

theorem planeGram [Fintype β] [DecidableEq β] {r : ℝ}
    (hr : 0 < r) (hn : (Fintype.card β : ℝ) = r) (f : α → β) :
    Gram (plane r f) := by
  let w (i : β) (x : α) : ℝ := if f x = i then 1 else 0
  let v (i : β) (x : α) : ℝ := r * w i x - 1
  have a (x : α) : ∑ i, w i x = 1 := by simp [w]
  have e (x y : α) : ∑ i, w i x * w i y = eqK f x y := by
    simp [eqK,w,eq_comm]
  have h := Gram.sum univ (fun i => fun x y => v i x * v i y)
    (fun i _ => Gram.atom (v i))
  convert Gram.scale (1/r) (by positivity) h using 1
  funext x y
  have b (i : β) : v i x * v i y =
      r^2 * (w i x * w i y) - r*w i x - r*w i y + 1 := by unfold v; ring
  simp only [Finset.sum_apply, b, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, e,
    a, sum_const, card_univ, nsmul_eq_mul, hn, plane]
  field_simp
  ring

/-- r is the field size. R is reduction of a triple, and f i is a linear
form representing a projective line. u i counts the selected points on it. -/
theorem localGram [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β]
    (A : K α) (R : α → γ) (s : Finset ι) (f : ι → α → β) (u : ι → ℝ)
    {r U : ℝ} (hr : 1 ≤ r) (hn : (Fintype.card β : ℝ) = r)
    (hu : 0 ≤ U) (hU : U ≤ 6*r) (hu₁ : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 3)
    (allPlanes : ∀ x y, ∑ i ∈ s, plane r (f i) x y = r^3 * eqK R x y - 1)
    (weighted : ∀ x y, ∑ i ∈ s, u i * plane r (f i) x y =
      r^2 * A x y + r^2 * (U-1) * eqK R x y - U) :
    Dominates (fun x y => 10*r*eqK R x y + 10/r) A := by
  have hp : 0 < r := by linarith
  have h (t : ℝ) (ht : t = 1 ∨ t = -1) :
      Gram (fun x y => 10*r*eqK R x y + 10/r + t*A x y) := by
    have hc : 0 ≤ 7*r^3 + t*r^2*(1-U) := by
      rw [show 7*r^3 + t*r^2*(1-U) = r^2*(7*r + t*(1-U)) by ring]
      apply mul_nonneg (sq_nonneg r)
      rcases ht with rfl|rfl <;> linarith
    have hd : 0 ≤ 10*r + 3 + t*U := by rcases ht with rfl|rfl <;> linarith
    have he (i : ι) (hi : i ∈ s) : 0 ≤ 3 + t*u i := by
      obtain ⟨h₁,h₂⟩ := hu₁ i hi
      rcases ht with rfl|rfl <;> linarith
    have hg := ((Gram.scale _ hc (eqGram R)).add (Gram.scale _ hd unitGram)).add
      (Gram.sum s (fun i x y => (3+t*u i) * plane r (f i) x y)
        (fun i hi => Gram.scale _ (he i hi) (planeGram hp hn (f i))))
    convert Gram.scale (1/r^2) (by positivity) hg using 1
    funext x y
    have hs : ∑ i ∈ s, (3+t*u i) * plane r (f i) x y =
        3*(r^3*eqK R x y - 1) + t*(r^2*A x y + r^2*(U-1)*eqK R x y - U) := by
      rw [← allPlanes, ← weighted, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    simp only [Pi.add_apply, Pi.one_apply, Finset.sum_apply, hs]
    field_simp
    ring
  constructor
  · change Gram (fun x y => 10*r*eqK R x y + 10/r + A x y)
    simpa only [one_mul] using h 1 (Or.inl rfl)
  · change Gram (fun x y => 10*r*eqK R x y + 10/r - A x y)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h (-1) (Or.inr rfl)

end Quartic.Kernel
