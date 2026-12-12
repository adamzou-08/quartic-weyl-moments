import Assembly
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! Additive energies for fourth powers and their positive shifts.
For each signed nonzero frequency the absolute gap is a divisor.
Strict increase of the fixed-gap difference makes this encoding injective. -/

set_option autoImplicit false
open Finset
namespace Quartic.FourthDiff
open Quartic.Assembly

def energy (S : Finset ℕ) (f : ℕ → ℤ) : ℕ :=
  (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun p =>
    f p.1.1 + f p.1.2 = f p.2.1 + f p.2.2).card

def fibre (S : Finset ℕ) (f : ℕ → ℤ) (n : ℤ) : ℕ :=
  ((S ×ˢ S).filter fun q => f q.1 - f q.2 = n).card

def fourth (x : ℕ) : ℤ := (x : ℤ) ^ 4

def Q (h x : ℕ) : ℤ := fourth (x + h) - fourth x

/-- Ordered pairs with a negative difference reverse to the positive fibre. -/
theorem fibre_neg (S : Finset ℕ) (f : ℕ → ℤ) (n : ℤ) :
    fibre S f (-n) = fibre S f n := by
  unfold fibre
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨x, y⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.swap_prod_mk] at h ⊢
    exact ⟨h.1.symm, by omega⟩
  · rintro ⟨x, y⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.swap_prod_mk] at h ⊢
    exact ⟨h.1.symm, by omega⟩

theorem fibre_zero (S : Finset ℕ) (f : ℕ → ℤ) (hf : StrictMono f) :
    fibre S f 0 = S.card := by
  unfold fibre
  rw [card_filter, sum_product]
  simp only [sub_eq_zero, hf.injective.eq_iff]
  calc
    _ = ∑ _i ∈ S, 1 := sum_congr rfl fun i hi => by simp [hi]
    _ = _ := by simp

/-- Each ordered pair of positive difference determines its positive gap,
which determines the pair uniquely once the frequency is fixed. -/
theorem positive_divisors (S : Finset ℕ) (f : ℕ → ℤ)
    (hf : StrictMono f)
    (hd : ∀ x k : ℕ, (k : ℤ) ∣ f (x + k) - f x)
    (hc : ∀ k, 0 < k → StrictMono (fun x => f (x + k) - f x))
    (n : ℤ) (hn : 0 < n) : fibre S f n ≤ n.natAbs.divisors.card := by
  have gap {x y : ℕ} (e : f x - f y = n) :
      0 < x - y ∧ f (y + (x - y)) - f y = n := by
    have lt := hf.lt_iff_lt.mp (sub_pos.mp (e.symm ▸ hn : 0 < f x - f y))
    exact ⟨Nat.sub_pos_of_lt lt, by rwa [Nat.add_sub_of_le lt.le]⟩
  unfold fibre
  apply card_le_card_of_injOn (fun q => q.1 - q.2)
  · rintro ⟨x,y⟩ hxy
    obtain ⟨_, he⟩ := gap (mem_filter.mp hxy).2
    have hdiv := hd y (x - y)
    rw [he] at hdiv
    refine Nat.mem_divisors.mpr ⟨?_, mt Int.natAbs_eq_zero.mp hn.ne'⟩
    simpa using Int.natAbs_dvd_natAbs.mpr hdiv
  · rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw (he : x - y = z - w)
    obtain ⟨hk, h₁⟩ := gap (mem_filter.mp hxy).2
    obtain ⟨hk', h₂⟩ := gap (mem_filter.mp hzw).2
    rw [← he] at h₂
    have hyw : y = w := (hc _ hk).injective (h₁.trans h₂.symm)
    exact Prod.ext (by omega : x = z) hyw

/-- Both signs, with the height restriction imposed only on S. -/
theorem fibre_bound (S : Finset ℕ) (f : ℕ → ℤ) (T : ℕ)
    (hf : StrictMono f)
    (hd : ∀ x k : ℕ, (k : ℤ) ∣ f (x + k) - f x)
    (hc : ∀ k, 0 < k → StrictMono (fun x => f (x + k) - f x))
    (hs : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ (T : ℤ))
    (n : ℤ) (hn : n ≠ 0) : fibre S f n ≤ maxTau T := by
  have pos (m : ℤ) (hm : 0 < m) : fibre S f m ≤ maxTau T := by
    by_cases h : fibre S f m = 0
    · exact h.le.trans (Nat.zero_le _)
    obtain ⟨⟨x,y⟩, hxy⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hmem, he⟩ := mem_filter.mp hxy
    have hx := (hs x (mem_product.mp hmem).1).2
    have hy := (hs y (mem_product.mp hmem).2).1
    have hle : m ≤ (T : ℤ) := he ▸ (sub_le_self _ hy).trans hx
    exact (positive_divisors S f hf hd hc m hm).trans
      (maxTau_bound (by omega) (by omega))
  rcases hn.lt_or_gt with hl | hg
  · rw [← fibre_neg]
    exact pos _ (neg_pos.mpr hl)
  · exact pos _ hg

/-- Count the same quadruples by moving one summand across each side. -/
theorem energy_eq (S : Finset ℕ) (f : ℕ → ℤ) :
    energy S f = ∑ p ∈ S ×ˢ S, fibre S f (f p.1 - f p.2) := by
  let P := S ×ˢ S
  calc
    _ = ((P ×ˢ P).filter fun q =>
        f q.2.1 - f q.2.2 = f q.1.1 - f q.1.2).card := by
      unfold energy
      refine card_nbij' (fun q => ((q.1.1,q.2.1),(q.2.2,q.1.2)))
        (fun q => ((q.1.1,q.2.2),(q.1.2,q.2.1))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      · intro q h
        simp only [P, mem_coe, mem_filter, mem_product] at h ⊢
        exact ⟨⟨⟨h.1.1.1,h.1.2.1⟩,⟨h.1.2.2,h.1.1.2⟩⟩, by omega⟩
      · intro q h
        simp only [P, mem_coe, mem_filter, mem_product] at h ⊢
        exact ⟨⟨⟨h.1.1.1,h.1.2.2⟩,⟨h.1.1.2,h.1.2.1⟩⟩, by omega⟩
    _ = _ := by
      rw [card_filter, sum_product]
      simp only [fibre, card_filter, P]

theorem energy_bound (S : Finset ℕ) (f : ℕ → ℤ) (K : ℕ)
    (hf : StrictMono f) (h : ∀ n, n ≠ 0 → fibre S f n ≤ K) :
    energy S f ≤ (1 + K) * S.card ^ 2 := by
  rw [energy_eq]
  calc
    _ ≤ ∑ p ∈ S ×ˢ S, ((if p.1 = p.2 then S.card else 0) + K) := by
      refine sum_le_sum fun p _ => ?_
      by_cases e : p.1 = p.2
      · rw [ite_eq_left e, e, sub_self, fibre_zero S f hf]
        exact Nat.le_add_right _ _
      · rw [ite_eq_right e, zero_add]
        exact h _ (sub_ne_zero.mpr (hf.injective.ne e))
    _ = _ := by
      have hdiag : (∑ p ∈ S ×ˢ S, if p.1 = p.2 then S.card else 0) = S.card ^ 2 := by
        rw [sum_product]
        calc
          _ = ∑ _i ∈ S, S.card := sum_congr rfl fun i hi => by simp [hi]
          _ = _ := by simp [sq]
      rw [sum_add_distrib, hdiag, sum_const, card_product, smul_eq_mul]
      ring

theorem fourth_mono : StrictMono fourth := by
  intro x y h
  exact pow_lt_pow_left₀ (Nat.cast_lt.mpr h) (by positivity) (by decide)

theorem fourth_gap (x k : ℕ) : (k : ℤ) ∣ fourth (x + k) - fourth x := by
  refine ⟨((x : ℤ) + k + x) * (((x : ℤ) + k) ^ 2 + (x : ℤ) ^ 2), ?_⟩
  unfold fourth
  push_cast
  ring

theorem Q_mono (h : ℕ) (hh : 0 < h) : StrictMono (Q h) := by
  intro x y e
  have hd : 0 < (y : ℤ) - x := sub_pos.mpr (Nat.cast_lt.mpr e)
  apply sub_pos.mp
  rw [show Q h y - Q h x = ((y : ℤ) - x) * h *
      (4 * ((x : ℤ)^2 + x*y + (y : ℤ)^2) + 6*h*((x : ℤ)+y) + 4*(h : ℤ)^2) by
    unfold Q fourth
    push_cast
    ring]
  positivity

theorem Q_gap (h x k : ℕ) : (k : ℤ) ∣ Q h (x + k) - Q h x := by
  rw [show Q h (x + k) - Q h x =
      (fourth (x + h + k) - fourth (x + h)) - (fourth (x + k) - fourth x) by
    unfold Q
    rw [add_right_comm x k h]
    ring]
  exact dvd_sub (fourth_gap _ _) (fourth_gap _ _)

/-- The second finite difference is strictly increasing in the base point. -/
theorem Q_convex (h : ℕ) (hh : 0 < h) (k : ℕ) (hk : 0 < k) :
    StrictMono (fun x => Q h (x + k) - Q h x) := by
  intro x y e
  have hd : 0 < (y : ℤ) - x := sub_pos.mpr (Nat.cast_lt.mpr e)
  apply sub_pos.mp
  change 0 < (Q h (y+k) - Q h y) - (Q h (x+k) - Q h x)
  rw [show (Q h (y+k) - Q h y) - (Q h (x+k) - Q h x) =
      12 * (h : ℤ) * k * ((y : ℤ) - x) * ((x : ℤ) + y + h + k) by
    unfold Q fourth
    push_cast
    ring]
  positivity

theorem fourth_fibre (M : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ M)
    (n : ℤ) (hn : n ≠ 0) : fibre S fourth n ≤ maxTau (M ^ 4) := by
  refine fibre_bound S fourth (M ^ 4) fourth_mono fourth_gap Q_mono ?_ n hn
  intro x hx
  rw [Nat.cast_pow]
  exact ⟨by unfold fourth; positivity, fourth_mono.monotone (hs x hx)⟩

theorem Q_fibre (M h : ℕ) (S : Finset ℕ) (hh : 0 < h)
    (hs : ∀ x ∈ S, x + h ≤ M) (n : ℤ) (hn : n ≠ 0) :
    fibre S (Q h) n ≤ maxTau (M ^ 4) := by
  refine fibre_bound S (Q h) (M ^ 4) (Q_mono h hh) (Q_gap h) (Q_convex h hh) ?_ n hn
  intro x hx
  rw [Nat.cast_pow]
  exact ⟨sub_nonneg.mpr (fourth_mono.monotone (Nat.le_add_right x h)),
    (sub_le_self _ (by unfold fourth; positivity : 0 ≤ fourth x)).trans
      (fourth_mono.monotone (hs x hx))⟩

theorem fourth_energy (M : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ M) :
    energy S fourth ≤ (1 + maxTau (M ^ 4)) * S.card ^ 2 :=
  energy_bound S fourth _ fourth_mono (fourth_fibre M S hs)

theorem Q_energy (M h : ℕ) (S : Finset ℕ) (hh : 0 < h)
    (hs : ∀ x ∈ S, x + h ≤ M) :
    energy S (Q h) ≤ (1 + maxTau (M ^ 4)) * S.card ^ 2 :=
  energy_bound S (Q h) _ (Q_mono h hh) (Q_fibre M h S hh hs)

end Quartic.FourthDiff
