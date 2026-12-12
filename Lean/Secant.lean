import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-! A rational point off the plane cubic supplies the direction at infinity
on a projective line. Dehomogenizing gives a polynomial of degree at most
three with explicitly nonzero cubic coefficient. -/
set_option autoImplicit false
open Polynomial Finset
namespace Quartic.Secant
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def cubic (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x : V) : F :=
  ∑ i, a i * (B x i)^3

theorem cubic_smul (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x : V) (r : F) :
    cubic a B (r • x) = r^3 * cubic a B x := by
  simp only [cubic, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

noncomputable def poly (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x y : V) : F[X] :=
  ∑ i, C (a i) * (C (B x i) * X + C (B y i)) ^ 3

theorem poly_eval (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x y : V) (t : F) :
    (poly a B x y).eval t = cubic a B (y + t • x) := by
  simp only [poly, cubic, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_C, eval_X,
    map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem linear_degree (r s : F) : (C r * X + C s).natDegree ≤ 1 := by
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · rw [natDegree_C]
    exact Nat.zero_le _

theorem poly_degree (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x y : V) :
    (poly a B x y).natDegree ≤ 3 := by
  unfold poly
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 3 (linear_degree _ _))

theorem poly_lead (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (x y : V) :
    (poly a B x y).coeff 3 = cubic a B x := by
  unfold poly cubic
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul]
  have hc : ((C (B x i) * X + C (B y i))^3).coeff 3 =
      (C (B x i) * X + C (B y i)).coeff 1 ^ 3 :=
    coeff_pow_of_natDegree_le (m := 3) (linear_degree _ _)
  rw [hc]
  simp

/-- Extend x to a basis of the two-dimensional vector kernel. -/
theorem second [FiniteDimensional F V] (dim : Module.finrank F V = 3)
    (l : Module.Dual F V) (hl : l ≠ 0) (x : V) (hx : l x = 0) (hn : x ≠ 0) :
    ∃ y : V, l y = 0 ∧ ∀ z : V, l z = 0 → ∃ u v : F, u • x + v • y = z := by
  let W := LinearMap.ker l
  let x' : W := ⟨x, LinearMap.mem_ker.mpr hx⟩
  have hx' : x' ≠ 0 := fun e => hn (congrArg Subtype.val e)
  have hd : Module.finrank F W = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    unfold W
    omega
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := F)
    (show 1 < Module.finrank F W by omega) hx'
  have hsp := hy.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hd])
  have hr : Set.range ![x',y] = ({x',y} : Set W) := by ext w; simp [Matrix.range_cons, or_comm]
  rw [hr] at hsp
  refine ⟨y.val, LinearMap.mem_ker.mp y.property, ?_⟩
  intro z hz
  let z' : W := ⟨z, LinearMap.mem_ker.mpr hz⟩
  have hz' : z' ∈ Submodule.span F ({x',y} : Set W) := by rw [hsp]; exact Submodule.mem_top
  obtain ⟨u,v,he⟩ := Submodule.mem_span_pair.mp hz'
  exact ⟨u,v,congrArg Subtype.val he⟩

/-- Intersection bound for a line admitting a rational point off the cubic. -/
theorem degree [Fintype F] [DecidableEq F] [FiniteDimensional F V]
    [Fintype (Projectivization F V)] (dim : Module.finrank F V = 3)
    (a : Fin 4 → F) (B : V →ₗ[F] (Fin 4 → F)) (l : Module.Dual F V) (hl : l ≠ 0)
    (off : ∃ x, l x = 0 ∧ cubic a B x ≠ 0) :
    ((Finset.univ : Finset (Projectivization F V)).filter
      (fun p => cubic a B p.rep = 0 ∧ l p.rep = 0)).card ≤ 3 := by
  classical
  obtain ⟨x,hx,hcx⟩ := off
  have hxn : x ≠ 0 := by
    intro e
    exact hcx (by simp [e, cubic])
  obtain ⟨y,_,hspan⟩ := second dim l hl x hx hxn
  let P := poly a B x y
  have hP : P ≠ 0 := by
    intro he
    apply hcx
    rw [← poly_lead a B x y]
    change P.coeff 3 = 0
    rw [he, coeff_zero]
  let point : F → Projectivization F V := fun t =>
    if h : y + t • x ≠ 0 then Projectivization.mk F (y + t • x) h
    else Projectivization.mk F x hxn
  refine le_trans (b := P.roots.toFinset.card) ?_
    (P.roots.toFinset_card_le.trans ((card_roots' P).trans (poly_degree a B x y)))
  apply card_le_card_of_surjOn point
  intro p hp
  obtain ⟨hc,hz⟩ := (mem_filter.mp hp).2
  obtain ⟨u,v,he⟩ := hspan p.rep hz
  have hv : v ≠ 0 := by
    intro e
    rw [e, zero_smul, add_zero] at he
    rw [← he, cubic_smul] at hc
    have hu := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp ((mul_eq_zero.mp hc).resolve_right hcx)
    exact p.rep_ne_zero (by rw [← he, hu, zero_smul])
  let t := v⁻¹ * u
  have ht : y + t • x = v⁻¹ • p.rep := by
    rw [← he, smul_add, inv_smul_smul₀ hv, ← mul_smul, add_comm]
  have ht0 : y + t • x ≠ 0 := by
    rw [ht]
    exact smul_ne_zero (inv_ne_zero hv) p.rep_ne_zero
  refine ⟨t, ?_, ?_⟩
  · apply Multiset.mem_toFinset.mpr
    apply (mem_roots hP).mpr
    change (poly a B x y).eval t = 0
    rw [poly_eval, ht, cubic_smul, hc, mul_zero]
  · unfold point
    rw [dite_eq_left ht0]
    exact ((Projectivization.mk_eq_mk_iff' F _ _ ht0 p.rep_ne_zero).mpr
      ⟨v⁻¹, ht.symm⟩).trans p.mk_rep

end Quartic.Secant

