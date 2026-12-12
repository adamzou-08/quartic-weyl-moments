import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! Cardinalities of the whole dual projective plane, of the pencil at a
point, and of the pencil through two distinct projective points. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
open scoped LinearAlgebra.Projectivization
open Finset
namespace Quartic.Pencil

/-- Pull an incidence condition on representatives back to a projective
subspace, without choosing any normalized representative. -/
theorem card_of_rep_mem {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [Fintype (ℙ F W)] (U : Submodule F W) (P : ℙ F W → Prop)
    [DecidablePred P] (ok : ∀ l, P l ↔ l.rep ∈ U) :
    ((univ : Finset (ℙ F W)).filter P).card = Nat.card (ℙ F U) := by
  let f : ℙ F U → ℙ F W := Projectivization.map U.subtype U.subtype_injective
  have hf (x : ℙ F U) : P (f x) := by
    apply (ok _).mpr
    rw [← x.mk_rep]
    unfold f
    rw [Projectivization.map_mk]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
      (U.subtype x.rep) (fun h => x.rep_ne_zero (Submodule.coe_eq_zero.mp h))
    rw [← ha]
    exact U.smul_mem (a : F) x.rep.property
  let g : ℙ F U → {l : ℙ F W // P l} := fun x => ⟨f x, hf x⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact (Projectivization.map_injective U.subtype U.subtype_injective)
        (congrArg Subtype.val h)
    · rintro ⟨l,hl⟩
      let w : U := ⟨l.rep, (ok l).mp hl⟩
      have hn : w ≠ 0 := fun h => l.rep_ne_zero (Submodule.coe_eq_zero.mpr h)
      refine ⟨Projectivization.mk F w hn, Subtype.ext ?_⟩
      exact l.mk_rep
  rw [← Fintype.card_subtype P, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

theorem card_filter_dim {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [Fintype (ℙ F W)] (U : Submodule F W) (P : ℙ F W → Prop)
    [DecidablePred P] {n : ℕ} (hr : Module.finrank F U = n)
    (ok : ∀ l, P l ↔ l.rep ∈ U) :
    ((univ : Finset (ℙ F W)).filter P).card = ∑ i ∈ range n, Fintype.card F ^ i := by
  rw [card_of_rep_mem U P ok, Projectivization.card_of_finrank F U hr, Nat.card_eq_fintype_card]

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype (ℙ F (Module.Dual F V))]

/-- There are q² + q + 1 projective classes of nonzero linear forms. -/
theorem total (dim : Module.finrank F V = 3) :
    Fintype.card (ℙ F (Module.Dual F V)) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  have hd : Module.finrank F (Module.Dual F V) = 3 := Subspace.dual_finrank_eq.trans dim
  rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank F _ hd]
  simp only [sum_range_succ, sum_range_zero, Nat.card_eq_fintype_card]
  ring

variable [DecidableEq F] [FiniteDimensional F V]

/-- The forms through one point constitute a projective line. -/
theorem through (dim : Module.finrank F V = 3) (p : ℙ F V) :
    ((univ : Finset (ℙ F (Module.Dual F V))).filter
      (fun l => l.rep p.rep = 0)).card = Fintype.card F + 1 := by
  have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq p.submodule
  rw [p.finrank_submodule, dim] at hr
  have hd : Module.finrank F p.submodule.dualAnnihilator = 2 := by omega
  refine (card_filter_dim p.submodule.dualAnnihilator _ hd ?_).trans ?_
  · intro l
    rw [Submodule.mem_dualAnnihilator, p.submodule_eq]
    change l.rep p.rep = 0 ↔ Submodule.span F {p.rep} ≤ LinearMap.ker l.rep
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  · simp

/-- Two distinct points span a two-dimensional linear subspace whose
annihilator has exactly one projective point. -/
theorem two (dim : Module.finrank F V = 3) (p q : ℙ F V) (h : p ≠ q) :
    ((univ : Finset (ℙ F (Module.Dual F V))).filter
      (fun l => l.rep p.rep = 0 ∧ l.rep q.rep = 0)).card = 1 := by
  let W := Submodule.span F ({p.rep, q.rep} : Set V)
  have hw : Module.finrank F W = 2 := by
    unfold W
    rw [← Matrix.range_cons_cons_empty p.rep q.rep ![]]
    simp [finrank_span_eq_card (Projectivization.linearIndependent_pair_iff_ne.mpr h)]
  have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [hw, dim] at hr
  have hd : Module.finrank F W.dualAnnihilator = 1 := by omega
  refine (card_filter_dim W.dualAnnihilator _ hd ?_).trans ?_
  · intro l
    rw [Submodule.mem_dualAnnihilator]
    change _ ↔ Submodule.span F ({p.rep, q.rep} : Set V) ≤ LinearMap.ker l.rep
    rw [Submodule.span_le]
    simp [Set.insert_subset_iff, LinearMap.mem_ker]
  · simp

end Quartic.Pencil
