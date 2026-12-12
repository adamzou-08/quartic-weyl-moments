import PlaneCounts
import Reduction

/-! Construct every field and incidence datum for the restricted integral cubic. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace Quartic.ConcretePlane
open Grid Kernel Rect Reduction PlaneCounts

variable {r : ℕ} [Fact r.Prime]

def code (r : ℕ) [Fact r.Prime] : ZMod r ≃ Fin r :=
  Fintype.equivFinOfCardEq (ZMod.card r)

def residues (r : ℕ) [Fact r.Prime] (x : Vec) : Fin r × Fin r × Fin r :=
  (code r (red r x 0),code r (red r x 1),code r (red r x 2))

theorem coords (x y : Vec) :
    eqK (residues r) x y = (if red r (x-y) = 0 then 1 else 0) := by
  have e : residues r x = residues r y ↔ red r (x-y) = 0 := by
    rw [red_sub, sub_eq_zero]
    simp only [residues, Prod.mk.injEq, Equiv.apply_eq_iff_eq]
    constructor
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    · intro h
      rw [h]
      exact ⟨rfl,rfl,rfl⟩
  simp only [eqK, e]

theorem coord_mask (x y : Vec) :
    eqK (residues r) x y = Expansion.mask r (x.1-y.1) (x.2.1-y.2.1) (x.2.2-y.2.2) := by
  rw [coords]
  have e : red r (x-y) = 0 ↔
      (r:ℤ) ∣ x.1-y.1 ∧ (r:ℤ) ∣ x.2.1-y.2.1 ∧ (r:ℤ) ∣ x.2.2-y.2.2 := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
  simp only [Expansion.mask, e]

abbrev Line (r : ℕ) [Fact r.Prime] := Ln (ZMod r) (Fin 3 → ZMod r)

def form (l : Line r) (x : Vec) : Fin r := code r (l.rep (red r x))

theorem test (l : Line r) (x y : Vec) : eqK (form l) x y =
    if l.rep (red r (x-y)) = 0 then 1 else 0 := by
  simp only [eqK, form, Equiv.apply_eq_iff_eq, red_sub, map_sub, sub_eq_zero]

theorem cubic_test (a : Four.Vec4) (B : Matrix (Fin 4) (Fin 3) ℤ) (x y : Vec) :
    relation (Four.restricted a (basis B)) r x y =
      if Secant.cubic (fun i => (a i : ZMod r)) (basisMod B r) (red r (x-y)) = 0
        then 1 else 0 := by
  simp only [relation, ← ZMod.intCast_zmod_eq_zero_iff_dvd, reduce_cubic, Secant.cubic]

theorem construct (a : Four.Vec4) (B : Matrix (Fin 4) (Fin 3) ℤ)
    (N : Matrix (Fin 3) (Fin 4) ℤ)
    (hb : ∀ j, ∑ i, (a i)^3 * B i j = 0) (hn : N * B = 1) (hr : ¬ r ∣ Good.E a) :
    Nonempty (Cubic.PlaneData (Four.restricted a (basis B)) r) := by
  classical
  let : Fintype (Pt (ZMod r) (Fin 3 → ZMod r)) := Fintype.ofFinite _
  have : Finite (Module.Dual (ZMod r) (Fin 3 → ZMod r)) :=
    Finite.of_injective (fun f => ⇑f) (fun _ _ h => LinearMap.ext (congrFun h))
  let : Fintype (Line r) := Fintype.ofFinite _
  have dim : Module.finrank (ZMod r) (Fin 3 → ZMod r) = 3 := by simp
  have sz : Fintype.card (Line r) = r^2+r+1 := by
    simpa only [ZMod.card] using Pencil.total dim
  have : Nonempty (Line r) := Fintype.card_pos_iff.mp (by rw [sz]; omega)
  let enc : Line r → ℕ := fun l => (Fintype.equivFin (Line r) l).val
  have hi : Function.Injective enc := fun _ _ h =>
    (Fintype.equivFin (Line r)).injective (Fin.ext h)
  let dec := Function.invFun enc
  have ed (l : Line r) : dec (enc l) = l := Function.leftInverse_invFun hi l
  let b := fun i => (a i : ZMod r)
  let Z := zeros b (basisMod B r)
  obtain ⟨h₆,ha,hav⟩ := Good.good a hr
  have hd := three dim b (basisMod B r) h₆ ha hav
    (Reduction.injective B N hn r) (Reduction.linear a B hb r)
  have hp (p : Pt (ZMod r) (Fin 3 → ZMod r)) :
      (univ.filter fun l : Line r => incident l p = true).card = r+1 := by
    simpa only [ZMod.card] using pencil_size dim p
  refine ⟨⟨residues r, coord_mask, univ.image enc, fun i => form (dec i),
    Z.card, fun i => Flags.weight Z incident (dec i), ?_,
    Flags.cap Z incident hp (Nat.Prime.pos (Fact.out : r.Prime)) sz hd,
    fun i _ => hd (dec i), ?_, ?_, ?_⟩⟩
  · rw [card_image_of_injective _ hi, card_univ, sz]
  · rw [sum_image hi.injOn]
    simp only [ed]
    exact Flags.flags Z incident hp
  · intro x y
    rw [sum_image hi.injOn]
    simp only [ed, test, coords]
    simpa only [ZMod.card] using raw dim (red r (x-y))
  · intro x y
    rw [sum_image hi.injOn]
    simp only [ed, test, coords, cubic_test]
    simpa only [ZMod.card] using weighted dim b (basisMod B r) (red r (x-y))

end Quartic.ConcretePlane
