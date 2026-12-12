import Incidence
import Grid
import Expansion
import BoxCost
import Reindex

/-! From local two-sided bounds to a finite box count, uniform in the centre. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
noncomputable section
namespace Quartic.Rect
open Kernel Grid Expansion

def relation (f : Vec → ℤ) (b : ℕ) : K Vec := fun x y =>
  if (b : ℤ) ∣ f (x-y) then 1 else 0

def major (r : ℕ) : K Vec := fun x y =>
  10*(r:ℝ)*mask r (x.1-y.1) (x.2.1-y.2.1) (x.2.2-y.2.2) + 10/r

def total (b : ℕ) : K Vec := fun x y => (10^b.primeFactors.card / (b:ℝ)) *
  ∑ q ∈ b.divisors, (q:ℝ)^2 * mask q (x.1-y.1) (x.2.1-y.2.1) (x.2.2-y.2.2)

theorem global_bound (f : Vec → ℤ) {b : ℕ} (hb : Squarefree b)
    (hloc : ∀ r ∈ b.primeFactors, Dominates (major r) (relation f r)) :
    Dominates (total b) (relation f b) := by
  have h := Dominates.prod b.primeFactors major (relation f) hloc
  have e : ∏ r ∈ b.primeFactors, major r = total b := by
    funext x y
    simp only [Finset.prod_apply, major, total]
    exact expansion hb _ _ _
  have a : ∏ r ∈ b.primeFactors, relation f r = relation f b := by
    funext x y
    simp only [Finset.prod_apply, relation]
    exact indicator hb _
  rwa [e,a] at h

def inc (p : Index) : Vec := (p.1,p.2.1,p.2.2)
def shift (c : Vec) (p : Index) : Vec := c + inc p

theorem lower (f : Vec → ℤ) (b X Y Z : ℕ) (c : Vec) (S : Finset Vec)
    (hs : ∀ z ∈ S, 2 * (z.1 - c.1).natAbs ≤ X ∧ 2 * (z.2.1 - c.2.1).natAbs ≤ Y ∧
      2 * (z.2.2 - c.2.2).natAbs ≤ Z)
    (hf : ∀ z ∈ S, (b:ℤ) ∣ f z) :
    (X:ℝ)*Y*Z*S.card ≤ 8 * bil (grid X Y Z) (relation f b) (shift c) inc := by
  have h := translated_lower X Y Z c S hs
  let D := grid X Y Z ×ˢ grid X Y Z
  have ht : (D.filter fun p => delta c p ∈ S) ⊆
      D.filter (fun p => (b : ℤ) ∣ f (shift c p.1 - inc p.2)) := by
    intro p hp
    have e : shift c p.1 - inc p.2 = delta c p := by
      simp only [shift, add_sub_assoc, inc, delta]
      rfl
    rw [mem_filter,e]
    exact ⟨(mem_filter.mp hp).1,hf _ (mem_filter.mp hp).2⟩
  have he : ((D.filter (fun p => (b : ℤ) ∣ f (shift c p.1 - inc p.2))).card : ℝ)
      = bil (grid X Y Z) (relation f b) (shift c) inc := by
    simp only [D, card_filter, sum_product, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, bil, relation]
  rw [← he]
  exact_mod_cast h.trans (Nat.mul_le_mul_left 8 (card_le_card ht))

theorem compare (f : Vec → ℤ) {b : ℕ} (hb : Squarefree b)
    (hloc : ∀ r ∈ b.primeFactors, Dominates (major r) (relation f r))
    (X Y Z : ℕ) (c : Vec) :
    bil (grid X Y Z) (relation f b) (shift c) inc ≤
    bil (grid X Y Z) (total b) inc inc := by
  apply (global_bound f hb hloc).translate
  simp only [bil, total, shift, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]

def divCost (b : ℕ) (X Y Z : ℝ) : ℝ :=
  ∑ q ∈ b.divisors, (X+q)*(Y+q)*(Z+q)/((b:ℝ)*q)

theorem upper (b X Y Z : ℕ) (hb : 0 < b) :
    bil (grid X Y Z) (total b) inc inc ≤
      10^b.primeFactors.card * ((X:ℝ)*Y*Z) * divCost b X Y Z := by
  let D := grid X Y Z ×ˢ grid X Y Z
  have h (q : ℕ) :
      (∑ i ∈ grid X Y Z, ∑ j ∈ grid X Y Z, mask q
        ((inc i).1-(inc j).1) ((inc i).2.1-(inc j).2.1) ((inc i).2.2-(inc j).2.2)) =
        ((D.filter (multiple q)).card : ℝ) := by
    simp only [D, card_filter, sum_product, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_zero, Nat.cast_one, inc, multiple, mask]
    rfl
  have es : bil (grid X Y Z) (total b) inc inc =
      10^b.primeFactors.card / (b:ℝ) *
      ∑ q ∈ b.divisors, (q:ℝ)^2 * ((D.filter (multiple q)).card : ℝ) := by
    unfold bil total
    simp only [← Finset.mul_sum]
    congr 1
    simp_rw [sum_comm (s := grid X Y Z) (t := b.divisors)]
    apply sum_congr rfl
    intro q _
    simp only [← Finset.mul_sum, h]
  rw [es, divCost, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' := Nat.pos_of_mem_divisors hq
  have he : (q:ℝ)^3 * (D.filter (multiple q)).card ≤
      (X:ℝ)*Y*Z*(X+q : ℝ)*(Y+q : ℝ)*(Z+q : ℝ) := by
    exact_mod_cast dvd_card_bound X Y Z q
  field_simp
  exact he

theorem count (f : Vec → ℤ) {b : ℕ} (hb : Squarefree b)
    (hloc : ∀ r ∈ b.primeFactors, Dominates (major r) (relation f r))
    {X Y Z : ℕ} (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (c : Vec) (S : Finset Vec)
    (hs : ∀ z ∈ S, 2 * (z.1 - c.1).natAbs ≤ X ∧ 2 * (z.2.1 - c.2.1).natAbs ≤ Y ∧
      2 * (z.2.2 - c.2.2).natAbs ≤ Z)
    (hf : ∀ z ∈ S, (b:ℤ) ∣ f z) :
    (S.card:ℝ) ≤ 8 * 10^b.primeFactors.card * BoxCost.cost b X Y Z := by
  have hp := Nat.pos_of_ne_zero hb.ne_zero
  have h := (compare f hb hloc X Y Z c).trans (upper b X Y Z hp)
  unfold divCost at h
  rw [BoxCost.reindex hp] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (X:ℝ)*Y*Z)
  refine (lower f b X Y Z c S hs hf).trans ?_
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans (le_of_eq (by ring))

end Quartic.Rect
