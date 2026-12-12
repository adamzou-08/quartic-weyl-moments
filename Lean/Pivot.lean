import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Two coordinate functionals on the plane cut out by a nonzero linear form. -/

set_option autoImplicit false

namespace Quartic.Pivot

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- After permuting the four output coordinates, the restriction of B to
the kernel of l admits two vectors with the identity as their first two rows. -/
theorem pivot (dim : Module.finrank F V = 3) (B : V →ₗ[F] (Fin 4 → F))
    (inj : Function.Injective B) (l : Module.Dual F V) (hl : l ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin 4)) (u v : V), l u = 0 ∧ l v = 0 ∧
      B u (σ 0) = 1 ∧ B u (σ 1) = 0 ∧ B v (σ 0) = 0 ∧ B v (σ 1) = 1 := by
  have coord (x : V) (hx : x ≠ 0) : ∃ i, B x i ≠ 0 := by
    by_contra! h
    exact hx (inj (by rw [map_zero]; exact funext h))
  -- The first pivot is a coordinate that is nonzero somewhere on the plane.
  have hdim : Module.finrank F (LinearMap.ker l) = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    omega
  obtain ⟨s, hs⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank F (LinearMap.ker l) by omega)
  obtain ⟨i, hi⟩ := coord s (fun e => hs (Submodule.coe_eq_zero.mp e))
  -- Killing that coordinate inside the plane leaves a line.
  let f : Module.Dual F (LinearMap.ker l) :=
    (LinearMap.proj i).comp (B.comp (LinearMap.ker l).subtype)
  have hf : f ≠ 0 := fun e => hi (show f s = 0 by rw [e, LinearMap.zero_apply])
  have hline : 0 < Module.finrank F (LinearMap.ker f) := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    omega
  obtain ⟨t, ht⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hline
  let y : V := t.val.val
  have hy : y ≠ 0 :=
    fun e => ht (Submodule.coe_eq_zero.mp (Submodule.coe_eq_zero.mp e))
  have hyi : B y i = 0 := t.property
  obtain ⟨j, hj⟩ := coord y hy
  have hij : i ≠ j := by rintro rfl; exact hj hyi
  -- Normalize both pivots, then clear the remaining off-diagonal entry.
  let v : V := (B y j)⁻¹ • y
  let u : V := (B s i)⁻¹ • ((s : V) - B s j • v)
  have hly : l y = 0 := t.val.property
  have hls : l s = 0 := s.property
  have hlv : l v = 0 := by simp [v, hly]
  have hlu : l u = 0 := by simp [u, hls, hlv]
  have hvi : B v i = 0 := by simp [v, hyi]
  have hvj : B v j = 1 := by simp [v, hj]
  have hui : B u i = 1 := by simp [u, hvi, hi]
  have huj : B u j = 0 := by simp [u, hvj]
  -- First move 0 to i, then move the image of 1 to j while fixing i.
  let τ := Equiv.swap (0 : Fin 4) i
  let σ := τ.trans (Equiv.swap (τ 1) j)
  have hτ : τ 0 = i := Equiv.swap_apply_left _ _
  have hiτ : i ≠ τ 1 := by rw [← hτ]; exact τ.injective.ne (by decide)
  have hσ₀ : σ 0 = i := by
    change Equiv.swap (τ 1) j (τ 0) = i
    rw [hτ, Equiv.swap_apply_of_ne_of_ne hiτ hij]
  have hσ₁ : σ 1 = j := Equiv.swap_apply_left _ _
  refine ⟨σ, u, v, hlu, hlv, ?_⟩
  rw [hσ₀, hσ₁]
  exact ⟨hui, huj, hvi, hvj⟩

end Quartic.Pivot
