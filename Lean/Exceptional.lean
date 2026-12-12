import Coeff
import Good
import MixedEnergy
import Mathlib.Data.Fintype.Pi

/-! Exceptional signed tuples by mixed fourth-power energy. -/
set_option autoImplicit false
open Finset
namespace Quartic.Tuple
open Quartic.FourthDiff Quartic.MixedEnergy

private def signedFourth (b : Bool) (x : ℕ) : ℤ :=
  if b then fourth x else -(fourth x)

private theorem signs (p : (ℕ × ℕ) × (ℕ × ℕ)) (s : Fin 4 → Bool) :
    Good.signed (coeff p) s = 0 →
      signedFourth (s 0) p.1.1 + signedFourth (s 1) p.1.2 =
        -signedFourth (s 2) p.2.1 + -signedFourth (s 3) p.2.2 := by
  unfold Good.signed
  rw [Fin.sum_univ_four]
  have hn (z : ℤ) : (-z)^4 = z^4 := by ring
  simp only [signedFourth, fourth, show coeff p 0 = (p.1.1 : ℤ) from rfl,
    show coeff p 1 = (p.1.2 : ℤ) from rfl, show coeff p 2 = -(p.2.1 : ℤ) from rfl,
    show coeff p 3 = -(p.2.2 : ℤ) from rfl, hn]
  intro h
  linarith only [h]

/-- Any of the sixteen signed sums may vanish. No primality condition
is needed for the exceptional-tuple count. -/
theorem exceptional (S : Finset ℕ) (P : ℕ) (hs : ∀ p ∈ S, p ≤ 2*P) :
    (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
      (fun p => ∃ s : Fin 4 → Bool, Good.signed (coeff p) s = 0)).card ≤
    16*((1+Assembly.maxTau ((2*P)^4))*S.card^2) := by
  let B := (S ×ˢ S) ×ˢ (S ×ˢ S)
  let C := fun s : Fin 4 → Bool => B.filter fun p => Good.signed (coeff p) s = 0
  let K := (1+Assembly.maxTau ((2*P)^4))*S.card^2
  have h (b : Bool) : energy S (signedFourth b) ≤ K := by
    cases b
    · change energy S (fun x => -fourth x) ≤ K
      rw [energy_neg]
      exact fourth_energy (2*P) S hs
    · exact fourth_energy (2*P) S hs
  have hh (b : Bool) : energy S (fun x => -signedFourth b x) ≤ K := by
    rw [energy_neg]; exact h b
  have one (s : Fin 4 → Bool) : (C s).card ≤ K := by
    refine le_trans ?_ (bound S S S S _ _ _ _ K (h (s 0)) (h (s 1)) (hh (s 2)) (hh (s 3)))
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, signs p s (mem_filter.mp hp).2⟩
  calc
    _ ≤ (univ.biUnion C).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hb,s,hs'⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨s, mem_univ _, mem_filter.mpr ⟨hb,hs'⟩⟩
    _ ≤ ∑ s, (C s).card := card_biUnion_le
    _ ≤ ∑ _s : Fin 4 → Bool, K := sum_le_sum fun s _ => one s
    _ = 16*K := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.nsmul_eq_mul]
      rfl

end Quartic.Tuple
