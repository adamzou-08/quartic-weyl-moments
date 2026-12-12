import FourthDiff

/-! A common upper bound on four individual additive energies also controls
the mixed energy. No assumption that a function is injective is required. -/

set_option autoImplicit false
open Finset
namespace Quartic.MixedEnergy
open Quartic.FourthDiff

def mixed (S₁ S₂ S₃ S₄ : Finset ℕ) (f₁ f₂ f₃ f₄ : ℕ → ℤ) : ℕ :=
  (((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)).filter fun p =>
    f₁ p.1.1 + f₂ p.1.2 = f₃ p.2.1 + f₄ p.2.2).card

variable {α : Type*}

def pairs (A B : Finset α) (f g : α → ℤ) : ℕ :=
  ((A ×ˢ B).filter fun p => f p.1 = g p.2).card

theorem pairs_eq (A B : Finset α) (f g : α → ℤ) (T : Finset ℤ) (h : A.image f ⊆ T) :
    pairs A B f g = ∑ n ∈ T,
      (A.filter fun x => f x = n).card * (B.filter fun y => g y = n).card := by
  unfold pairs
  rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := T)
    (fun _ hp => h (mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1))]
  refine sum_congr rfl fun n _ => ?_
  rw [← card_product, ← filter_product, filter_filter]
  exact congrArg Finset.card (filter_congr fun p _ => by omega)

/-- Pointwise 2ab ≤ a²+b², summed over the common frequency support. -/
theorem pairs_bound (A B : Finset α) (f g : α → ℤ) (K : ℕ)
    (hf : pairs A A f f ≤ K) (hg : pairs B B g g ≤ K) : pairs A B f g ≤ K := by
  let T := A.image f ∪ B.image g
  have ha : A.image f ⊆ T := subset_union_left
  have hb : B.image g ⊆ T := subset_union_right
  have h : 2 * pairs A B f g ≤ pairs A A f f + pairs B B g g := by
    rw [pairs_eq A B f g T ha, pairs_eq A A f f T ha, pairs_eq B B g g T hb,
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_assoc, ← sq, ← sq]
    exact two_mul_le_add_sq _ _
  omega

/-- Switch from a sum of two functions to their two separate difference counts. -/
theorem reindex (A B : Finset ℕ) (f g : ℕ → ℤ) :
    mixed A B A B f g f g = pairs (A ×ˢ A) (B ×ˢ B)
      (fun p => f p.1 - f p.2) (fun p => g p.1 - g p.2) := by
  unfold mixed pairs
  refine card_nbij' (fun q => ((q.1.1,q.2.1),(q.2.2,q.1.2)))
    (fun q => ((q.1.1,q.2.2),(q.1.2,q.2.1))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro q h
    simp only [mem_coe, mem_filter, mem_product] at h ⊢
    exact ⟨⟨⟨h.1.1.1,h.1.2.1⟩,⟨h.1.2.2,h.1.1.2⟩⟩, by omega⟩
  · intro q h
    simp only [mem_coe, mem_filter, mem_product] at h ⊢
    exact ⟨⟨⟨h.1.1.1,h.1.2.2⟩,⟨h.1.1.2,h.1.2.1⟩⟩, by omega⟩

theorem two_bound (A B : Finset ℕ) (f g : ℕ → ℤ) (K : ℕ)
    (hf : energy A f ≤ K) (hg : energy B g ≤ K) : mixed A B A B f g f g ≤ K := by
  rw [reindex]
  apply pairs_bound
  · rw [← reindex]
    exact hf
  · rw [← reindex]
    exact hg

theorem bound (S₁ S₂ S₃ S₄ : Finset ℕ) (f₁ f₂ f₃ f₄ : ℕ → ℤ) (K : ℕ)
    (h₁ : energy S₁ f₁ ≤ K) (h₂ : energy S₂ f₂ ≤ K)
    (h₃ : energy S₃ f₃ ≤ K) (h₄ : energy S₄ f₄ ≤ K) :
    mixed S₁ S₂ S₃ S₄ f₁ f₂ f₃ f₄ ≤ K :=
  pairs_bound (S₁ ×ˢ S₂) (S₃ ×ˢ S₄) (fun p => f₁ p.1 + f₂ p.2)
    (fun p => f₃ p.1 + f₄ p.2) K
    (two_bound S₁ S₂ f₁ f₂ K h₁ h₂) (two_bound S₃ S₄ f₃ f₄ K h₃ h₄)

theorem energy_mul (S : Finset ℕ) (f : ℕ → ℤ) (c : ℤ) (hc : c ≠ 0) :
    energy S (fun x => c * f x) = energy S f := by
  unfold energy
  refine congrArg Finset.card (filter_congr fun p _ => ?_)
  rw [← mul_add, ← mul_add, mul_right_inj' hc]

theorem energy_neg (S : Finset ℕ) (f : ℕ → ℤ) :
    energy S (fun x => -f x) = energy S f := by
  simpa only [neg_one_mul] using energy_mul S f (-1) (by decide)

end Quartic.MixedEnergy
