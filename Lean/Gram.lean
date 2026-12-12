import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite sums of positive rank-one kernels. The two-sided bound is stable
under entrywise products and controls cross sums on two translated boxes. -/
set_option autoImplicit false
open Finset
namespace Quartic.Kernel
abbrev K (α : Type*) := α → α → ℝ
variable {α ι : Type*}

inductive Gram : K α → Prop where
  | atom (f : α → ℝ) : Gram (fun x y => f x * f y)
  | add {A B : K α} : Gram A → Gram B → Gram (A + B)
  | scale {A : K α} (c : ℝ) : 0 ≤ c → Gram A → Gram (fun x y => c * A x y)

theorem unitGram : Gram (1 : K α) := by
  simpa [show (1 : K α) = (fun _ _ => (1 : ℝ)) from rfl] using
    Gram.atom (fun _ : α => (1:ℝ))

theorem Gram.sum (s : Finset ι) (F : ι → K α) (h : ∀ i ∈ s, Gram (F i)) :
    Gram (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    simpa [show (0 : K α) = (fun _ _ => (0:ℝ)) from rfl] using
      Gram.atom (fun _ : α => (0:ℝ))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Gram.atom_mul (f : α → ℝ) {B : K α} (h : Gram B) :
    Gram ((fun x y => f x * f y) * B : K α) := by
  induction h with
  | atom g =>
    convert Gram.atom (fun x => f x * g x) using 1
    funext x y
    simp only [Pi.mul_apply]
    ring
  | add _ _ ha hb => rw [mul_add]; exact .add ha hb
  | @scale A c hc _ ih =>
    convert Gram.scale c hc ih using 1
    funext x y
    simp only [Pi.mul_apply]
    ring

theorem Gram.mul {A B : K α} (h : Gram A) (k : Gram B) : Gram (A * B) := by
  induction h with
  | atom f => exact Gram.atom_mul f k
  | add _ _ ha hb => rw [add_mul]; exact .add ha hb
  | @scale A c hc _ ih =>
    convert Gram.scale c hc ih using 1
    funext x y
    simp only [Pi.mul_apply]
    ring

structure Dominates (B A : K α) : Prop where
  plus : Gram (B+A)
  minus : Gram (B-A)

theorem Dominates.mul {B A D C : K α} (h : Dominates B A) (k : Dominates D C) :
    Dominates (B*D) (A*C) := by
  constructor
  · convert Gram.scale (1/2) (by norm_num)
      ((h.plus.mul k.plus).add (h.minus.mul k.minus)) using 1
    funext x y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · convert Gram.scale (1/2) (by norm_num)
      ((h.plus.mul k.minus).add (h.minus.mul k.plus)) using 1
    funext x y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring

theorem Dominates.prod (s : Finset ι) (B A : ι → K α)
    (h : ∀ i ∈ s, Dominates (B i) (A i)) :
    Dominates (∏ i ∈ s, B i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    constructor
    · exact .add unitGram unitGram
    rw [sub_self]
    simpa [show (0 : K α) = (fun _ _ => (0:ℝ)) from rfl] using
      Gram.atom (fun _ : α => (0:ℝ))
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def bil (s : Finset ι) (A : K α) (f g : ι → α) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, A (f i) (g j)

theorem bil_add (s : Finset ι) (A B : K α) (f g : ι → α) :
    bil s (A+B) f g = bil s A f g + bil s B f g := by
  simp only [bil, Pi.add_apply, sum_add_distrib]

theorem bil_sub (s : Finset ι) (A B : K α) (f g : ι → α) :
    bil s (A-B) f g = bil s A f g - bil s B f g := by
  simp only [bil, Pi.sub_apply, sum_sub_distrib]

theorem bil_scale (s : Finset ι) (A : K α) (f g : ι → α) (c : ℝ) :
    bil s (fun x y => c * A x y) f g = c * bil s A f g := by
  simp only [bil, Finset.mul_sum]

theorem Gram.compare {A : K α} (h : Gram A) (s : Finset ι) (f g : ι → α) (t : ℝ) :
    2*t*bil s A f g ≤ bil s A f f + t^2*bil s A g g := by
  induction h with
  | atom a =>
    simp only [bil, ← Finset.mul_sum, ← Finset.sum_mul]
    nlinarith [sq_nonneg ((∑ i ∈ s, a (f i)) - t*(∑ j ∈ s, a (g j)))]
  | add _ _ ha hb =>
    simp only [bil_add]
    linarith
  | @scale A c hc _ ih =>
    simp only [bil_scale]
    linarith [mul_le_mul_of_nonneg_left ih hc]

theorem Dominates.translate {B A : K α} (h : Dominates B A)
    (s : Finset ι) (f g : ι → α) (ht : bil s B f f = bil s B g g) :
    bil s A f g ≤ bil s B g g := by
  have i := h.plus.compare s f g 1
  have j := h.minus.compare s f g (-1)
  simp only [bil_add, bil_sub] at i j
  linarith

end Quartic.Kernel
