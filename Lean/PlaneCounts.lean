import NoLine
import Flags
import Pencil
import Good
import Mathlib.Basic.Real.Basic

/-! Projective incidence counts over an actual finite field. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Finset
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace Quartic.PlaneCounts
open Secant

variable {F V : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
abbrev Pt (F V : Type) [Field F] [AddCommGroup V] [Module F V] := ℙ F V
abbrev Ln (F V : Type) [Field F] [AddCommGroup V] [Module F V] := ℙ F (Module.Dual F V)

def incident (l : Ln F V) (p : Pt F V) : Bool := decide (l.rep p.rep = 0)

variable [Fintype (Pt F V)] [Fintype (Ln F V)]

def zeros (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) : Finset (Pt F V) :=
  univ.filter fun p => cubic a B p.rep = 0

omit [Fintype (Pt F V)] in
theorem pencil_size (dim : Module.finrank F V = 3) (p : Pt F V) :
    (univ.filter fun l : Ln F V => incident l p = true).card = Fintype.card F + 1 := by
  simpa only [incident, decide_eq_true_eq] using Pencil.through dim p

omit [Fintype (Pt F V)] in
theorem joint (dim : Module.finrank F V = 3) (p q : Pt F V) (hne : p ≠ q) :
    (univ.filter fun l : Ln F V => incident l p = true ∧ incident l q = true).card = 1 := by
  simpa only [incident, decide_eq_true_eq] using Pencil.two dim p q hne

omit [Fintype (Ln F V)] in
theorem three (dim : Module.finrank F V = 3) (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F))
    (h6 : (6:F) ≠ 0) (ha : ∀ i, a i ≠ 0) (avoid : Good.avoid a)
    (inj : Function.Injective B) (lin : ∀ x, ∑ i, a i^3 * B x i = 0) (l : Ln F V) :
    Flags.weight (zeros a B) incident l ≤ 3 := by
  have o := NoLine.off dim a B h6 ha avoid inj lin l.rep l.rep_ne_zero
  simpa only [Flags.weight, zeros, incident, decide_eq_true_eq, filter_filter]
    using Secant.degree dim a B l.rep l.rep_ne_zero o

variable [DecidableEq V]
omit [Fintype (Pt F V)] in
theorem raw (dim : Module.finrank F V = 3) (w : V) :
    (∑ l : Ln F V, if l.rep w = 0 then (1:ℝ) else 0) =
      (Fintype.card F : ℝ) + 1 + (Fintype.card F : ℝ)^2 * (if w = 0 then 1 else 0) := by
  by_cases hw : w = 0
  · subst w
    simp [Pencil.total dim, Ln]
    ring
  rw [ite_eq_right hw, mul_zero, add_zero]
  let q := Projectivization.mk F w hw
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F w hw
  have e (l : Ln F V) : l.rep w = 0 ↔ incident l q = true := by
    simp [incident,q,← hu,Units.smul_def]
  simp_rw [e]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, pencil_size dim]
  simp

theorem weighted (dim : Module.finrank F V = 3) (a : Fin 4 → F)
    (B : V →ₗ[F] (Fin 4 → F)) (w : V) :
    (∑ l : Ln F V, (Flags.weight (zeros a B) incident l : ℝ) *
      (if l.rep w = 0 then 1 else 0)) =
      ((zeros a B).card : ℝ) + (Fintype.card F : ℝ) *
      ((if cubic a B w = 0 then 1 else 0) +
        (((zeros a B).card : ℝ)-1)*(if w = 0 then 1 else 0)) := by
  classical
  by_cases hw : w = 0
  · subst w
    have hz : cubic a B 0 = 0 := by simp [cubic]
    simp only [hz, map_zero, ite_true, mul_one, ← Nat.cast_sum,
      Flags.flags _ _ (pencil_size dim), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  let q := Projectivization.mk F w hw
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F w hw
  have e (l : Ln F V) : l.rep w = 0 ↔ incident l q = true := by
    simp [incident,q,← hu,Units.smul_def]
  have em : q ∈ zeros a B ↔ cubic a B w = 0 := by
    simp [zeros,q,← hu,Units.smul_def,cubic_smul]
  have hf := congrArg (Nat.cast : ℕ → ℝ)
    (Flags.through (zeros a B) incident (pencil_size dim) (joint dim) q)
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_add, em] at hf
  simp only [e, mul_ite, mul_one, mul_zero, ite_eq_right hw, add_zero]
  rw [hf]

end Quartic.PlaneCounts
