import Rectangle
import Assembly

/-! A finite form of the cubic count. The remaining assumptions are projective
incidence data and a lattice chart. There is no estimate on a translated box,
a Fourier transform, a divisor fibre or the number of solutions among them. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset
noncomputable section
namespace Quartic.Cubic
open Grid Rect Kernel Layer Assembly

/-- Ordinary (uncentred) counts in a projective plane. Line labels are
natural numbers. Coordinates on the residue field can be encoded by Fin r. -/
structure PlaneData (f : Vec → ℤ) (r : ℕ) where
  reduce : Vec → (Fin r × Fin r × Fin r)
  reduction : ∀ x y, eqK reduce x y = Expansion.mask r
    (x.1-y.1) (x.2.1-y.2.1) (x.2.2-y.2.2)
  lines : Finset ℕ
  form : ℕ → Vec → Fin r
  points : ℕ
  onLine : ℕ → ℕ
  size : lines.card = r^2 + r + 1
  cap : points ≤ 6*r
  degree : ∀ i ∈ lines, onLine i ≤ 3
  flags : ∑ i ∈ lines, onLine i = points*(r+1)
  pencil : ∀ x y, ∑ i ∈ lines, eqK (form i) x y =
    (r:ℝ)+1 + (r:ℝ)^2 * eqK reduce x y
  through : ∀ x y, ∑ i ∈ lines, (onLine i:ℝ) * eqK (form i) x y =
    (points:ℝ) + r * (relation f r x y + ((points:ℝ)-1)*eqK reduce x y)

theorem from_plane {f : Vec → ℤ} {r : ℕ} (hr : 1 ≤ r) (W : PlaneData f r) :
    Dominates (major r) (relation f r) := by
  have size : (W.lines.card:ℝ) = (r:ℝ)^2 + r + 1 := by exact_mod_cast W.size
  have hf : ∑ i ∈ W.lines, (W.onLine i:ℝ) = (W.points:ℝ)*(r+1) := by
    exact_mod_cast W.flags
  have h : major r = fun x y => 10*(r:ℝ)*eqK W.reduce x y + 10/r := by
    funext x y
    rw [major, W.reduction]
  rw [h]
  apply localGram (relation f r) W.reduce W.lines W.form (fun i => (W.onLine i:ℝ))
    (U := W.points) (by exact_mod_cast hr) (by simp) (by positivity) (by exact_mod_cast W.cap)
  · intro i hi
    exact ⟨by positivity, by exact_mod_cast W.degree i hi⟩
  · intro x y
    simp only [plane, sum_sub_distrib, ← mul_sum, W.pencil, sum_const, nsmul_eq_mul, size]
    ring
  · intro x y
    have he (i : ℕ) : (W.onLine i:ℝ) * plane (r:ℝ) (W.form i) x y =
        r * ((W.onLine i:ℝ) * eqK (W.form i) x y) - W.onLine i := by
      unfold plane
      ring
    simp only [he, sum_sub_distrib, ← mul_sum, W.through, hf]
    ring

variable {α : Type*}

/-- Chart data obtained on paper from the basis of the kernel of L. -/
structure Chart (A : Finset α) (C L : α → ℤ) (f : Vec → ℤ) (X Y Z : ℕ) where
  coord : α → Vec
  center : ℤ → Vec
  unique : ∀ a ∈ A, ∀ b ∈ A, L a = L b → coord a = coord b → a = b
  reduce : ∀ a ∈ A, L a ∣ C a - f (coord a)
  size : ∀ a ∈ A, 2*((coord a).1 - (center (L a)).1).natAbs ≤ X ∧
    2*((coord a).2.1 - (center (L a)).2.1).natAbs ≤ Y ∧
    2*((coord a).2.2 - (center (L a)).2.2).natAbs ≤ Z

theorem level_estimate {A : Finset α} {C L : α → ℤ} {f : Vec → ℤ} {X Y Z : ℕ}
    (chart : Chart A C L f X Y Z) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    {T b : ℕ} (hb : Squarefree b) (hT : b ≤ T)
    (geo : ∀ r ∈ b.primeFactors, Nonempty (PlaneData f r))
    (t : ℤ) (ht : (b:ℤ) ∣ t) :
    (level A C L t b : ℝ) ≤ (8*(maxTau T : ℝ)^4)*BoxCost.cost b X Y Z := by
  classical
  let S := A.filter fun a => L a = t ∧ (b:ℤ) ∣ C a
  have hc : level A C L t b = (S.image chart.coord).card := by
    symm
    apply card_image_of_injOn
    intro a ha d hd he
    obtain ⟨ha',hta,_⟩ := mem_filter.mp ha
    obtain ⟨hd',htd,_⟩ := mem_filter.mp hd
    exact chart.unique a ha' d hd' (hta.trans htd.symm) he
  have hl (r : ℕ) (hr : r ∈ b.primeFactors) : Dominates (major r) (relation f r) :=
    from_plane (Nat.prime_of_mem_primeFactors hr).pos (geo r hr).some
  have h₁ := Nat.pos_of_ne_zero hb.ne_zero
  rw [hc]
  refine (Rect.count f hb hl hx hy hz (chart.center t) _ ?_ ?_).trans ?_
  · intro z hz'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz'
    obtain ⟨ha',hta,_⟩ := mem_filter.mp ha
    simpa only [hta] using chart.size a ha'
  · intro z hz'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz'
    obtain ⟨ha',hta,hd⟩ := mem_filter.mp ha
    have e : (b:ℤ) ∣ L a := hta.symm ▸ ht
    have g := dvd_sub hd (e.trans (chart.reduce a ha'))
    simpa using g
  · have hp : 0 ≤ BoxCost.cost b X Y Z := by
      unfold BoxCost.cost
      positivity
    have htau : (b.divisors.card:ℝ) ≤ maxTau T := by exact_mod_cast maxTau_bound h₁ hT
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Expansion.tenBound hb).trans (pow_le_pow_left₀ (by positivity) htau 4)) (by norm_num)) hp

/-- The finite bound for all actual ordered pairs, including every zero level shift.
R is an auxiliary j-th root bound, not the shift cutoff of the original paper. -/
theorem proposition_three (A : Finset α) (G : Finset ℕ) (C L : α → ℤ) (f : Vec → ℤ)
    {T E R j k X Y Z : ℕ}
    (hg : G.card ≤ T) (hl : ∀ z ∈ A, (L z).natAbs ≤ T)
    (he : E ≠ 0) (hj : 0 < j) (hr : T ≤ R^j) (hk : T ≤ 2^k)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hX : X ≤ T) (hY : Y ≤ T) (hZ : Z ≤ T)
    (chart : Chart A C L f X Y Z)
    (geo : ∀ r : ℕ, r.Prime → ¬ r ∣ E → r ≤ T → Nonempty (PlaneData f r)) :
    (((A ×ˢ G).filter fun q => C q.1 + (q.2 : ℤ)^2 * L q.1 = 0).card : ℝ) ≤
    3 * (8*(maxTau T:ℝ)^4) * ((maxTau T:ℝ) *
      (4 * ((X:ℝ)*Y*Z) * ((maxTau ((E*T)^j):ℝ) * ((R : ℝ)+1)) * (k+1)
        + 4 * (T : ℝ)^2)) := by
  apply assemble A G C L hg hl he hj hr hk (by exact_mod_cast hx)
    (by exact_mod_cast hy) (by exact_mod_cast hz) (by exact_mod_cast hX)
    (by exact_mod_cast hY) (by exact_mod_cast hZ) (by positivity)
  intro n hn t ht
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  obtain ⟨d,sq,_,e⟩ := goodRad_spec n E
  have bT := (goodRad_bounds hn₁ E).2.trans hn₂
  apply level_estimate chart hx hy hz sq bT
  · intro r h
    rw [e] at h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact geo r (Nat.prime_of_mem_primeFactors h₁) h₂
      ((Nat.le_of_dvd hn₁ (Nat.dvd_of_mem_primeFactors h₁)).trans hn₂)
  · have hd : (goodRad n E : ℤ) ∣ (n:ℤ) := by exact_mod_cast d
    rcases ht with rfl | rfl | rfl
    · exact hd
    · exact dvd_neg.mpr hd
    · exact dvd_zero _

end Quartic.Cubic
