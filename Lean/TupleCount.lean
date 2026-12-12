import TupleWeight
import ShiftIntegral
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Orthogonality followed by an exact regrouping of the ordered labelled
solutions, retaining the four shift labels and their multiplicities. -/
set_option autoImplicit false
open Finset
namespace Quartic.Tuple
open Quartic.FourthDiff Quartic.ShiftSupport Quartic.FourierIntegral

abbrev FourLabels (α : Type) := (α × α) × (α × α)

theorem mem_term (M g : ℕ) (S : Finset ℕ) (u : ℕ × ℕ) :
    u ∈ terms M g S ↔ u.1 ∈ S ∧ u.2 ∈ Icc 1 (M - g * u.1) := by
  simp only [terms, mem_filter, mem_product, mem_range, mem_Icc]
  constructor
  · rintro ⟨⟨hp,_⟩,hx,hh⟩
    exact ⟨hp,hx,by omega⟩
  · rintro ⟨hp,hx,hh⟩
    exact ⟨⟨hp,by omega⟩,hx,by omega⟩

theorem freq_Q (g : ℕ) (u : ℕ × ℕ) : freq g u = Q (g * u.1) u.2 := by
  simp [freq, Q, FourthDiff.fourth]

def labelled (M g : ℕ) (S : Finset ℕ) : Finset (FourLabels (ℕ × ℕ)) :=
  ((terms M g S ×ˢ terms M g S) ×ˢ (terms M g S ×ˢ terms M g S)).filter fun p =>
    freq g p.1.1 + freq g p.1.2 = freq g p.2.1 + freq g p.2.2

def starts (M g : ℕ) (p : FourLabels ℕ) : Finset (FourLabels ℕ) :=
  ((Icc 1 (M-g*p.1.1) ×ˢ Icc 1 (M-g*p.1.2)) ×ˢ
    (Icc 1 (M-g*p.2.1) ×ˢ Icc 1 (M-g*p.2.2))).filter fun x =>
    Q (g*p.1.1) x.1.1 + Q (g*p.1.2) x.1.2 =
    Q (g*p.2.1) x.2.1 + Q (g*p.2.2) x.2.2

def splitLabels (u : FourLabels (ℕ × ℕ)) : Σ _ : FourLabels ℕ, FourLabels ℕ :=
  ⟨((u.1.1.1,u.1.2.1),(u.2.1.1,u.2.2.1)),
   ((u.1.1.2,u.1.2.2),(u.2.1.2,u.2.2.2))⟩

def joinLabels (v : Σ _ : FourLabels ℕ, FourLabels ℕ) : FourLabels (ℕ × ℕ) :=
  (((v.1.1.1,v.2.1.1),(v.1.1.2,v.2.1.2)),
    ((v.1.2.1,v.2.2.1),(v.1.2.2,v.2.2.2)))

theorem count (M g : ℕ) (S : Finset ℕ) :
    (labelled M g S).card = ∑ p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)), weight M p g := by
  change _ = ∑ p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)), (starts M g p).card
  rw [← card_sigma]
  refine card_nbij' splitLabels joinLabels ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro u hu
    simp only [mem_coe, labelled, mem_filter, mem_product, mem_term, freq_Q] at hu
    simp only [mem_coe, splitLabels, mem_sigma, starts, mem_product, mem_filter]
    obtain ⟨⟨⟨⟨hp,hx⟩,⟨hq,hy⟩⟩,⟨⟨hr,hz⟩,⟨hs,ht⟩⟩⟩,he⟩ := hu
    exact ⟨⟨⟨hp,hq⟩,⟨hr,hs⟩⟩,⟨⟨⟨hx,hy⟩,⟨hz,ht⟩⟩,he⟩⟩
  · intro v hv
    simp only [mem_coe, mem_sigma, starts, mem_product, mem_filter] at hv
    simp only [mem_coe, joinLabels, labelled, mem_filter, mem_product, mem_term, freq_Q]
    obtain ⟨⟨⟨hp,hq⟩,⟨hr,hs⟩⟩,⟨⟨⟨hx,hy⟩,⟨hz,ht⟩⟩,he⟩⟩ := hv
    exact ⟨⟨⟨⟨hp,hx⟩,⟨hq,hy⟩⟩,⟨⟨hr,hz⟩,⟨hs,ht⟩⟩⟩,he⟩

theorem count_sum (M : ℕ) (S G : Finset ℕ) :
    ∑ g ∈ G, (labelled M g S).card =
    ∑ p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)), ∑ g ∈ G, weight M p g := by
  simp_rw [count]
  rw [sum_comm]

theorem H_eq (M L : ℕ) (S : Finset ℕ) :
    H M L S = ((∑ p ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)), ∑ g ∈ Icc 1 (M/L),
      weight M p g : ℕ) : ℝ) := by
  rw [H, ← count_sum, Nat.cast_sum]
  exact sum_congr rfl fun g _ => shift_fourth_count M g S

end Quartic.Tuple

