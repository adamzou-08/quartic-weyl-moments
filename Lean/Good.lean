import Split
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Good primes for a signed diagonal quartic tuple. The explicit excluded
integer controls every coordinate permutation at once. -/
set_option autoImplicit false
open Finset
namespace Quartic.Good

def avoid {F : Type} [Field F] (a : Fin 4 → F) : Prop :=
  ∀ σ : Equiv.Perm (Fin 4),
    ¬ ((a (σ 0)^8 = a (σ 2)^8 ∧ a (σ 1)^8 = a (σ 3)^8) ∨
       (a (σ 0)^8 = a (σ 3)^8 ∧ a (σ 1)^8 = a (σ 2)^8))

def signed {R : Type} [CommRing R] (a : Fin 4 → R) (s : Fin 4 → Bool) : R :=
  ∑ i, if s i then a i^4 else -(a i^4)

def E (a : Fin 4 → ℤ) : ℕ :=
  6 * (∏ i, (a i).natAbs) * ∏ s : Fin 4 → Bool, (signed a s).natAbs

theorem flip {F : Type} [Field F] {u v : F} (h : u^8 = v^8) :
    ∃ t : Bool, (if t then v^4 else -(v^4)) = -(u^4) := by
  rcases Quartic.Split.signs h with e | e
  · exact ⟨false, by simp [e]⟩
  · exact ⟨true, by simp [e]⟩

theorem avoid_of_signed {F : Type} [Field F] (a : Fin 4 → F)
    (h : ∀ s : Fin 4 → Bool, signed a s ≠ 0) : avoid a := by
  intro σ hp
  have impossible (u v : Bool)
      (h₂ : (if u then a (σ 2)^4 else -(a (σ 2)^4)) +
        (if v then a (σ 3)^4 else -(a (σ 3)^4)) = -(a (σ 0)^4 + a (σ 1)^4)) :
      False := by
    let s : Fin 4 → Bool := fun i => if i = 2 then u else if i = 3 then v else true
    apply h (fun j => s (σ.symm j))
    unfold signed
    rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
    simp only [Equiv.symm_apply_apply, s]
    simp [add_assoc] at h₂ ⊢
    rw [h₂]
    ring
  rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · obtain ⟨u, hu⟩ := flip h₁
    obtain ⟨v, hv⟩ := flip h₂
    exact impossible u v (by rw [hu, hv]; ring)
  · obtain ⟨v, hv⟩ := flip h₁
    obtain ⟨u, hu⟩ := flip h₂
    exact impossible u v (by rw [hu, hv]; ring)

theorem cast_signed (a : Fin 4 → ℤ) {R : Type} [CommRing R] (s : Fin 4 → Bool) :
    ((signed a s : ℤ) : R) = signed (fun i => (a i : R)) s := by
  unfold signed
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem good (a : Fin 4 → ℤ) {r : ℕ} [Fact r.Prime] (hr : ¬ r ∣ E a) :
    (6 : ZMod r) ≠ 0 ∧ (∀ i, (a i : ZMod r) ≠ 0) ∧
      avoid (fun i => (a i : ZMod r)) := by
  have unit (n : ℤ) (hd : n.natAbs ∣ E a) : (n : ZMod r) ≠ 0 := by
    intro e
    exact hr ((Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mp e)).trans hd)
  refine ⟨?_, ?_, avoid_of_signed _ ?_⟩
  · have hd : (6 : ℤ).natAbs ∣ E a := by
      unfold E
      exact dvd_mul_of_dvd_left (dvd_mul_right 6 _) _
    simpa using unit 6 hd
  · intro i
    apply unit
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => (a j).natAbs) (mem_univ i)) _) _
  · intro s
    rw [← cast_signed]
    apply unit
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t => (signed a t).natAbs) (mem_univ s)) _

theorem E_pos (a : Fin 4 → ℤ) (ha : ∀ i, a i ≠ 0)
    (hs : ∀ s : Fin 4 → Bool, signed a s ≠ 0) : 0 < E a := by
  unfold E
  exact Nat.mul_pos (Nat.mul_pos (by decide)
    (prod_pos fun i _ => Int.natAbs_pos.mpr (ha i)))
    (prod_pos fun s _ => Int.natAbs_pos.mpr (hs s))

theorem E_bound (a : Fin 4 → ℤ) {B : ℕ} (ha : ∀ i, (a i).natAbs ≤ B) :
    E a ≤ 6 * B^4 * (4 * B^4)^16 := by
  have hs (s : Fin 4 → Bool) : (signed a s).natAbs ≤ 4 * B^4 := by
    unfold signed
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin 4, B^4 := by
        apply sum_le_sum
        intro i _
        split <;> simpa [Int.natAbs_pow] using Nat.pow_le_pow_left (ha i) 4
      _ = _ := by simp
  unfold E
  calc
    _ ≤ 6 * (∏ _i : Fin 4, B) * ∏ _s : Fin 4 → Bool, (4 * B^4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 6 (prod_le_prod fun i _ => ha i))
        (prod_le_prod fun s _ => hs s)
    _ = _ := by simp

end Quartic.Good
