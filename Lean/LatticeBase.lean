import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! An integral split basis of the kernel of a primitive linear form on ℤ⁴.
The two matrices are integral, and their product in the ambient space
removes precisely the component along the chosen Bézout vector. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Quartic.LatticeBase

abbrev Vec4 := Fin 4 → ℤ
abbrev Vec3 := Fin 3 → ℤ

/-- Projection along u onto the integral kernel. It uses no division. -/
noncomputable def proj (f : Vec4 →ₗ[ℤ] ℤ) (u : Vec4) (hu : f u = 1) :
    Vec4 →ₗ[ℤ] LinearMap.ker f :=
  LinearMap.codRestrict _ (LinearMap.id - f.smulRight u) fun z => by
    rw [LinearMap.mem_ker]
    change f (z - f z • u) = 0
    rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]

theorem proj_apply (f : Vec4 →ₗ[ℤ] ℤ) (u : Vec4) (hu : f u = 1) (z : Vec4) :
    (proj f u hu z : Vec4) = z - f z • u := rfl

/-- The primitive form splits off one copy of ℤ, so its integral kernel
is free of rank three. Freeness is the standard PID result. -/
theorem rank_three (f : Vec4 →ₗ[ℤ] ℤ) (u : Vec4) (hu : f u = 1) :
    Module.finrank ℤ (LinearMap.ker f) = 3 := by
  let π := proj f u hu
  have hs : Function.Bijective (π.prod f) := by
    constructor
    · intro x y h
      have h₁ : π x = π y := congrArg Prod.fst h
      have h₂ : f x = f y := congrArg Prod.snd h
      have h₃ := congrArg (fun v : LinearMap.ker f => (v : Vec4)) h₁
      change x - f x • u = y - f y • u at h₃
      rw [h₂] at h₃
      rw [← sub_add_cancel x (f y • u), h₃, sub_add_cancel]
    · rintro ⟨v,t⟩
      have hv : f (v : Vec4) = 0 := LinearMap.mem_ker.mp v.property
      have hft : f ((v : Vec4) + t • u) = t := by
        rw [map_add, map_smul, hv, hu, smul_eq_mul, mul_one, zero_add]
      refine ⟨(v : Vec4) + t • u, Prod.ext (Subtype.ext ?_) hft⟩
      change (v : Vec4) + t • u - f ((v : Vec4) + t • u) • u = (v : Vec4)
      rw [hft, add_sub_cancel_right]
  have h := (LinearEquiv.ofBijective (π.prod f) hs).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
  omega

/-- A pair of inverse coordinate maps on the kernel, extended to the
ambient module by projecting along u. -/
theorem split_maps (f : Vec4 →ₗ[ℤ] ℤ) (u : Vec4) (hu : f u = 1) :
    ∃ (b : Vec3 →ₗ[ℤ] Vec4) (n : Vec4 →ₗ[ℤ] Vec3),
      (∀ x, f (b x) = 0) ∧ (∀ x, n (b x) = x) ∧
      (∀ z, b (n z) = z - f z • u) ∧ n u = 0 := by
  let e : Vec3 ≃ₗ[ℤ] LinearMap.ker f :=
    LinearEquiv.ofFinrankEq _ _ (by rw [rank_three f u hu, Module.finrank_pi, Fintype.card_fin])
  let b := (LinearMap.ker f).subtype.comp e.toLinearMap
  let n := e.symm.toLinearMap.comp (proj f u hu)
  have hb (x : Vec3) : f (b x) = 0 := LinearMap.mem_ker.mp (e x).property
  refine ⟨b, n, hb, ?_, ?_, ?_⟩
  · intro x
    have h : proj f u hu (b x) = e x := by
      apply Subtype.ext
      rw [proj_apply, hb, zero_smul, sub_zero]
      rfl
    change e.symm (proj f u hu (b x)) = x
    rw [h, LinearEquiv.symm_apply_apply]
  · intro z
    change (e (e.symm (proj f u hu z)) : Vec4) = _
    rw [LinearEquiv.apply_symm_apply, proj_apply]
  · have h : proj f u hu u = 0 := by
      apply Subtype.ext
      rw [proj_apply, hu, one_smul, sub_self]
      rfl
    change e.symm (proj f u hu u) = 0
    rw [h, map_zero]

/-- The columns of B form an integral basis of the lattice. The matrix N
recovers coordinates and kills the chosen complementary primitive direction. -/
theorem exists_basis (h : Fin 4 → ℤ)
    (primitive : ∃ u : Fin 4 → ℤ, ∑ i, h i * u i = 1) :
    ∃ (B : Matrix (Fin 4) (Fin 3) ℤ) (N : Matrix (Fin 3) (Fin 4) ℤ) (u : Fin 4 → ℤ),
      (∑ i, h i * u i = 1) ∧ (∀ j, ∑ i, h i * B i j = 0) ∧ N * B = 1 ∧
      (∀ z : Fin 4 → ℤ, (∑ i, h i * z i) = 0 → B.mulVec (N.mulVec z) = z) ∧
      (∀ z : Fin 4 → ℤ, B.mulVec (N.mulVec z) + (∑ i, h i * z i) • u = z) ∧
      N.mulVec u = 0 := by
  obtain ⟨u, hu⟩ := primitive
  let f : Vec4 →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ h
  obtain ⟨b, n, hb, hnb, hbn, hnu⟩ := split_maps f u hu
  refine ⟨LinearMap.toMatrix' b, LinearMap.toMatrix' n, u, hu, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hb (Pi.single j 1)
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext hnb)
  · intro z hz
    change f z = 0 at hz
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hbn, hz, zero_smul, sub_zero]
  · intro z
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hbn]
    exact sub_add_cancel _ (f z • u)
  · rw [LinearMap.toMatrix'_mulVec, hnu]

end Quartic.LatticeBase
