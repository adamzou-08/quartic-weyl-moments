import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-! Interval differences for the triangular majorant in a translated box.
All counts are ordered. The two projections used below keep the end points
of the interval explicit and work for the empty interval too. -/
set_option autoImplicit false
open Finset
namespace Quartic.Triangle

def congruent (L q : ℕ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter fun p => p.1 % q = p.2 % q

def differences (L : ℕ) (n : ℤ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter fun p => (p.1 : ℤ) - p.2 = n

/-- On congruent pairs, x and the quotient of y by q recover y. -/
theorem congruent_card_le (L q : ℕ) :
    (congruent L q).card ≤ L * (L / q + 1) := by
  have bound : (congruent L q).card ≤ (range L ×ˢ range (L / q + 1)).card := by
    apply card_le_card_of_injOn (fun p => (p.1, p.2 / q))
    · intro p hp
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨hx, mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hy))))⟩
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hr he
      obtain ⟨hxu, hq⟩ : x = u ∧ y / q = v / q := Prod.mk.inj he
      have hm : y % q = v % q := by
        calc
          y % q = x % q := (mem_filter.mp hp).2.symm
          _ = u % q := by rw [hxu]
          _ = v % q := (mem_filter.mp hr).2
      refine Prod.ext hxu ?_
      change y = v
      calc
        y = y % q + q * (y / q) := (Nat.mod_add_div y q).symm
        _ = v % q + q * (v / q) := by rw [hm, hq]
        _ = v := Nat.mod_add_div v q
  simpa only [card_product, card_range] using bound

/-- Exact triangular multiplicity, including negative differences and both tails. -/
theorem difference_card (L : ℕ) (n : ℤ) :
    (differences L n).card = L - n.natAbs := by
  suffices h : (differences L n).card = (range (L - n.natAbs)).card by
    simpa only [card_range] using h
  apply Nat.le_antisymm
  · apply card_le_card_of_injOn (fun p => min p.1 p.2)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hxy, he⟩ := mem_filter.mp hp
      have hx : x < L := mem_range.mp (mem_product.mp hxy).1
      have hy : y < L := mem_range.mp (mem_product.mp hxy).2
      change (x : ℤ) - y = n at he
      apply mem_range.mpr
      change min x y < L - n.natAbs
      omega
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hr he
      have hp' : (x : ℤ) - y = n := (mem_filter.mp hp).2
      have hr' : (u : ℤ) - v = n := (mem_filter.mp hr).2
      change min x y = min u v at he
      exact Prod.ext (show x = u by omega) (show y = v by omega)
  · apply card_le_card_of_injOn (fun k => (k + n.toNat, k + (-n).toNat))
    · intro k hk
      have hk' := mem_range.mp hk
      apply mem_filter.mpr
      change (k + n.toNat, k + (-n).toNat) ∈ range L ×ˢ range L ∧
        ((k + n.toNat : ℕ) : ℤ) - ((k + (-n).toNat : ℕ) : ℤ) = n
      exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega⟩
    · intro k _ j _ he
      exact Nat.add_right_cancel (Prod.mk.inj he).1

theorem triangle_lower (L : ℕ) (n : ℤ) (hn : 2 * n.natAbs ≤ L) :
    L ≤ 2 * (differences L n).card := by
  rw [difference_card]
  omega

/-- The bound also applies to a box centred at any integer c. -/
theorem translated_lower (L : ℕ) (c z : ℤ) (hz : 2 * (z - c).natAbs ≤ L) :
    L ≤ 2 * ((range L ×ˢ range L).filter fun p =>
      c + ((p.1 : ℤ) - p.2) = z).card := by
  have hs : ((range L ×ˢ range L).filter fun p =>
      c + ((p.1 : ℤ) - p.2) = z) = differences L (z - c) := by
    apply filter_congr
    intro p _
    omega
  rw [hs]
  exact triangle_lower L (z - c) hz

/-- The predicate selected by summing characters of order dividing q. -/
theorem dvd_filter (L q : ℕ) :
    ((range L ×ˢ range L).filter fun p =>
      (q : ℤ) ∣ (p.1 : ℤ) - p.2) = congruent L q := by
  apply filter_congr
  intro p _
  rw [← Nat.modEq_iff_dvd]
  exact eq_comm

/-- The estimate with all denominators cleared, for direct use after orthogonality. -/
theorem dvd_card_bound (L q : ℕ) :
    q * ((range L ×ˢ range L).filter fun p =>
      (q : ℤ) ∣ (p.1 : ℤ) - p.2).card ≤ L * (L + q) := by
  rw [dvd_filter]
  refine (Nat.mul_le_mul_left q (congruent_card_le L q)).trans ?_
  rw [Nat.mul_left_comm q L, Nat.mul_add, Nat.mul_one]
  exact Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.mul_div_le L q) q)

end Quartic.Triangle
