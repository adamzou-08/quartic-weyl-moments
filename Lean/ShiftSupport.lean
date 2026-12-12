import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Finite frequency counts for the prime-shift reduction. Take P to be
the primes of the chosen interval. The counting identities hold for any P.
The Fourier integral interpretation is not part of this file. -/
set_option autoImplicit false
open Finset
namespace Quartic.ShiftSupport

/-- Terms (p,x) of S_g, with 1 ≤ x and x + gp ≤ M. -/
def terms (M g : ℕ) (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ range (M+1)).filter fun u => 1 ≤ u.2 ∧ u.2 + g*u.1 ≤ M

def freq (g : ℕ) (u : ℕ × ℕ) : ℤ :=
  ((u.2 : ℤ) + (g : ℤ)*u.1)^4 - (u.2 : ℤ)^4

def mult (M g : ℕ) (P : Finset ℕ) (m : ℤ) : ℕ :=
  ((terms M g P).filter fun v => freq g v = m).card

/-- Ordered pairs of terms with frequency difference n, counted with multiplicities. -/
def coeff (M g : ℕ) (P : Finset ℕ) (n : ℤ) : ℕ :=
  ∑ u ∈ terms M g P, ((terms M g P).filter fun v => freq g u - freq g v = n).card

theorem freq_dvd (g : ℕ) (u : ℕ × ℕ) : (g : ℤ) ∣ freq g u := by
  let x : ℤ := u.2
  let p : ℤ := u.1
  refine ⟨p * (4*x^3 + 6*x^2*g*p + 4*x*(g*p)^2 + (g*p)^3), ?_⟩
  unfold freq
  dsimp only [x,p]
  ring

theorem support (M g : ℕ) (P : Finset ℕ) (n : ℤ) (h : coeff M g P n ≠ 0) :
    (g : ℤ) ∣ n := by
  by_contra bad
  apply h
  unfold coeff
  refine sum_eq_zero fun u _ => card_filter_eq_zero_iff.mpr ?_
  intro v _ eq
  apply bad
  rw [← eq]
  obtain ⟨a, ha⟩ := freq_dvd g u
  obtain ⟨b, hb⟩ := freq_dvd g v
  exact ⟨a-b, by rw [ha, hb, mul_sub]⟩

theorem zero_count (M g : ℕ) (P : Finset ℕ) :
    coeff M g P 0 = ∑ u ∈ terms M g P, mult M g P (freq g u) := by
  unfold coeff mult
  refine sum_congr rfl fun u _ => ?_
  simp_rw [sub_eq_zero, eq_comm (a := freq g u)]

theorem zero_energy (M g : ℕ) (P : Finset ℕ) :
    coeff M g P 0 = ∑ m ∈ (terms M g P).image (freq g), (mult M g P m)^2 := by
  rw [zero_count, sum_comp]
  simp [mult, sq]

theorem zero_bound (M g : ℕ) (P : Finset ℕ) (K : ℕ)
    (h : ∀ m ∈ (terms M g P).image (freq g), mult M g P m ≤ K) :
    coeff M g P 0 ≤ P.card * M * K := by
  rw [zero_count]
  have hcard : (terms M g P).card ≤ P.card * M := by
    have hs : terms M g P ⊆ P ×ˢ (range (M+1)).erase 0 := by
      intro u hu
      obtain ⟨hp, hx⟩ := mem_filter.mp hu
      exact mem_product.mpr ⟨(mem_product.mp hp).1,
        mem_erase.mpr ⟨by omega, (mem_product.mp hp).2⟩⟩
    simpa using card_le_card hs
  calc
    _ ≤ ∑ _u ∈ terms M g P, K := sum_le_sum fun u hu => h _ (mem_image_of_mem _ hu)
    _ = (terms M g P).card * K := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- A positive shift gives a strictly increasing quartic difference. -/
theorem freq_strict {g p : ℕ} (hg : 0 < g) (hp : 0 < p) :
    StrictMono (fun x : ℕ => freq g (p,x)) := by
  intro x y hxy
  let t : ℤ := (g : ℤ)*p
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 < (y : ℤ) - x := sub_pos.mpr (Nat.cast_lt.mpr hxy)
  apply sub_pos.mp
  rw [show freq g (p,y) - freq g (p,x) =
      ((y : ℤ)-x)*t*(4*((x : ℤ)^2 + x*y + (y : ℤ)^2) + 6*t*(x+y) + 4*t^2) by
    dsimp [freq,t]
    ring]
  positivity

theorem freq_pos {g : ℕ} {u : ℕ × ℕ} (hg : 0 < g) (hp : 0 < u.1) :
    0 < freq g u := by
  have hh : 0 < freq g (u.1,0) := by
    simp only [freq, Nat.cast_zero, zero_add, zero_pow (by decide : 4 ≠ 0), sub_zero]
    positivity
  exact lt_of_lt_of_le hh ((freq_strict hg hp).monotone (Nat.zero_le u.2))

/-- For fixed g, the first coordinate p injects each fibre into the divisors of |m|. -/
theorem mult_divisors (M g : ℕ) (P : Finset ℕ) (hg : 0 < g)
    (hp : ∀ p ∈ P, 0 < p) (m : ℤ) :
    mult M g P m ≤ m.natAbs.divisors.card := by
  have hpos (u : ℕ × ℕ) (hu : u ∈ terms M g P) : 0 < u.1 :=
    hp _ (mem_product.mp (mem_filter.mp hu).1).1
  unfold mult
  apply card_le_card_of_injOn Prod.fst
  · intro u hu
    obtain ⟨ht, he⟩ := mem_filter.mp hu
    rw [← he]
    refine Nat.mem_divisors.mpr ⟨?_, mt Int.natAbs_eq_zero.mp (freq_pos hg (hpos u ht)).ne'⟩
    have hd : (u.1 : ℤ) ∣ freq g u := by
      simpa only [freq, mul_comm (u.1 : ℤ) (g : ℤ)] using freq_dvd u.1 (g,u.2)
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  · rintro ⟨p,x⟩ hu ⟨q,y⟩ hv (he : p = q)
    subst q
    have h := (freq_strict hg (hpos _ (mem_filter.mp hu).1)).injective
    exact Prod.ext rfl (h ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))

theorem zero_divisor_bound (M g : ℕ) (P : Finset ℕ) (hg : 0 < g)
    (hp : ∀ p ∈ P, 0 < p) :
    coeff M g P 0 ≤ P.card * M *
      ((terms M g P).image (freq g)).sup (fun m => m.natAbs.divisors.card) := by
  apply zero_bound
  intro m hm
  exact (mult_divisors M g P hg hp m).trans (le_sup (f := fun m : ℤ => m.natAbs.divisors.card) hm)

/-- Maximum divisor count up to the ambient quartic height. -/
def tauCap (M : ℕ) := (range (M^4+1)).sup fun n => n.divisors.card

theorem zero_uniform (M g : ℕ) (P : Finset ℕ) (hg : 0 < g)
    (hp : ∀ p ∈ P, 0 < p) :
    coeff M g P 0 ≤ P.card * M * tauCap M := by
  apply zero_bound
  intro m hm
  apply (mult_divisors M g P hg hp m).trans
  apply le_sup (f := fun n : ℕ => n.divisors.card)
  rw [mem_range, Nat.lt_succ_iff]
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
  have hp' := hp _ (mem_product.mp (mem_filter.mp hu).1).1
  have hle : (u.2 : ℤ) + (g : ℤ)*u.1 ≤ (M : ℤ) := by
    exact_mod_cast (mem_filter.mp hu).2.2
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [Int.natCast_natAbs, abs_of_pos (freq_pos hg hp'), Nat.cast_pow]
  exact (sub_le_self _ (by positivity : (0 : ℤ) ≤ (u.2 : ℤ)^4)).trans
    (pow_le_pow_left₀ (by positivity) hle _)

theorem all_zero_uniform (M : ℕ) (P G : Finset ℕ)
    (hg : ∀ g ∈ G, 0 < g) (hp : ∀ p ∈ P, 0 < p) :
    ∑ g ∈ G, coeff M g P 0 ≤ G.card * (P.card * M * tauCap M) := by
  simpa using sum_le_card_nsmul G (fun g => coeff M g P 0)
    (P.card * M * tauCap M) (fun g h => zero_uniform M g P (hg g h) hp)

end Quartic.ShiftSupport
