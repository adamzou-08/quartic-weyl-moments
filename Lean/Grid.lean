import Triangle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Ordered grid differences in three dimensions. Triangular lower bounds and
the congruence estimate are consequences of one-dimensional pair counting. -/
set_option autoImplicit false
open Finset
namespace Quartic.Grid

abbrev Index := ℕ × ℕ × ℕ
abbrev Vec := ℤ × ℤ × ℤ

def grid (X Y Z : ℕ) : Finset Index :=
  range X ×ˢ (range Y ×ˢ range Z)

def delta (c : Vec) (p : Index × Index) : Vec :=
  (c.1 + ((p.1.1 : ℤ) - p.2.1), c.2.1 + ((p.1.2.1 : ℤ) - p.2.2.1),
   c.2.2 + ((p.1.2.2 : ℤ) - p.2.2.2))

abbrev multiple (q : ℕ) (p : Index × Index) : Prop :=
  (q : ℤ) ∣ (p.1.1 : ℤ) - p.2.1 ∧
  (q : ℤ) ∣ (p.1.2.1 : ℤ) - p.2.2.1 ∧
  (q : ℤ) ∣ (p.1.2.2 : ℤ) - p.2.2.2

/-- Pair the coordinates before applying one-dimensional predicates. -/
theorem factor_card (X Y Z : ℕ) (P Q R : ℕ × ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] :
    ((grid X Y Z ×ˢ grid X Y Z).filter fun p =>
      P (p.1.1,p.2.1) ∧ Q (p.1.2.1,p.2.2.1) ∧ R (p.1.2.2,p.2.2.2)).card =
    ((range X ×ˢ range X).filter P).card *
      (((range Y ×ˢ range Y).filter Q).card * ((range Z ×ˢ range Z).filter R).card) := by
  rw [← card_product, ← card_product]
  refine card_nbij'
    (fun p => ((p.1.1,p.2.1), (p.1.2.1,p.2.2.1), (p.1.2.2,p.2.2.2)))
    (fun t => ((t.1.1,t.2.1.1,t.2.2.1), (t.1.2,t.2.1.2,t.2.2.2)))
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p hp
    simp only [grid, mem_coe, mem_filter, mem_product] at hp ⊢
    tauto
  · intro p hp
    simp only [grid, mem_coe, mem_filter, mem_product] at hp ⊢
    tauto

theorem single_lower (X Y Z : ℕ) (c z : Vec)
    (hx : 2 * (z.1 - c.1).natAbs ≤ X) (hy : 2 * (z.2.1 - c.2.1).natAbs ≤ Y)
    (hz : 2 * (z.2.2 - c.2.2).natAbs ≤ Z) :
    X * Y * Z ≤ 8 * ((grid X Y Z ×ˢ grid X Y Z).filter fun p => delta c p = z).card := by
  let P := fun p : ℕ × ℕ => c.1 + ((p.1 : ℤ) - p.2) = z.1
  let Q := fun p : ℕ × ℕ => c.2.1 + ((p.1 : ℤ) - p.2) = z.2.1
  let R := fun p : ℕ × ℕ => c.2.2 + ((p.1 : ℤ) - p.2) = z.2.2
  have hf : ((grid X Y Z ×ˢ grid X Y Z).filter fun p => delta c p = z) =
      ((grid X Y Z ×ˢ grid X Y Z).filter fun p =>
        P (p.1.1,p.2.1) ∧ Q (p.1.2.1,p.2.2.1) ∧ R (p.1.2.2,p.2.2.2)) := by
    apply filter_congr
    intro p _
    simp only [delta, Prod.ext_iff, P, Q, R]
  rw [hf, factor_card]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Triangle.translated_lower _ _ _ hx)
    (Triangle.translated_lower _ _ _ hy)) (Triangle.translated_lower _ _ _ hz)).trans ?_
  unfold P Q R
  exact le_of_eq (by ring)

theorem translated_lower (X Y Z : ℕ) (c : Vec) (S : Finset Vec)
    (hs : ∀ z ∈ S, 2 * (z.1 - c.1).natAbs ≤ X ∧ 2 * (z.2.1 - c.2.1).natAbs ≤ Y ∧
      2 * (z.2.2 - c.2.2).natAbs ≤ Z) :
    X * Y * Z * S.card ≤
      8 * ((grid X Y Z ×ˢ grid X Y Z).filter fun p => delta c p ∈ S).card := by
  rw [← sum_card_fiberwise_eq_card_filter, mul_sum, Nat.mul_comm (X*Y*Z),
    ← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun z hz => single_lower X Y Z c z (hs z hz).1
    (hs z hz).2.1 (hs z hz).2.2

theorem dvd_card_bound (X Y Z q : ℕ) :
    q^3 * ((grid X Y Z ×ˢ grid X Y Z).filter (multiple q)).card ≤
    X * Y * Z * (X+q) * (Y+q) * (Z+q) := by
  let P := fun p : ℕ × ℕ => (q : ℤ) ∣ (p.1 : ℤ) - p.2
  rw [show ((grid X Y Z ×ˢ grid X Y Z).filter (multiple q)).card =
        _ from factor_card X Y Z P P P]
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Triangle.dvd_card_bound X q)
    (Triangle.dvd_card_bound Y q)) (Triangle.dvd_card_bound Z q)
  unfold P
  convert h using 1 <;> ring

end Quartic.Grid
