import Proposition
import Mathlib.Tactic.Ring

/-! Concrete cubic and linear forms in the original four variables.
Only the representation by integral lattice coordinates and control of
their widths are needed for the chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset
namespace Quartic.Four
open Grid Cubic Assembly

abbrev Vec4 := Fin 4 → ℤ

def C (a z : Vec4) : ℤ := ∑ i, a i * (z i)^3
def L (a z : Vec4) : ℤ := ∑ i, (a i)^3 * z i

/-- Restriction of the cubic to the image of the coordinate map. -/
def restricted (a : Vec4) (B : Vec → Vec4) (x : Vec) : ℤ := C a (B x)

/-- Congruence from the exact integral decomposition, valid also at t=0. -/
theorem reduction (a z u y : Vec4) (t : ℤ)
    (h : ∀ i, z i = t * u i + y i) : t ∣ C a z - C a y := by
  unfold C
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  refine ⟨a i * u i * ((t*u i)^2 + 3*t*u i*y i + 3*(y i)^2), ?_⟩
  rw [h i]
  ring

theorem linear_bound {H D : ℕ} {a z : Vec4}
    (ha : ∀ i, (a i).natAbs ≤ H) (hz : ∀ i, (z i).natAbs ≤ D) :
    (L a z).natAbs ≤ 4 * H^3 * D := by
  unfold L
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 4, H^3 * D := by
      apply sum_le_sum
      intro i _
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (ha i) _) (hz i)
    _ = _ := by simp [mul_assoc]

theorem prime_scale {P M : ℕ} {a z : Vec4}
    (ha : ∀ i, (a i).natAbs ≤ 2*P) (hz : ∀ i, (z i).natAbs ≤ 2*M) :
    (L a z).natAbs ≤ 64*M*P^3 := by
  refine (linear_bound ha hz).trans_eq ?_
  ring

/-- Only coordinate widths and a reconstruction identity are required.
For a kernel basis B and L(u)=1 the identity reads z=L(z)u+B(coord z). -/
def chart {A : Finset Vec4} {a u : Vec4} {B : Vec → Vec4}
    {coord : Vec4 → Vec} {center : ℤ → Vec} {X Y Z : ℕ}
    (rep : ∀ z ∈ A, ∀ i, z i = L a z * u i + B (coord z) i)
    (width : ∀ z ∈ A, 2*((coord z).1 - (center (L a z)).1).natAbs ≤ X ∧
      2*((coord z).2.1 - (center (L a z)).2.1).natAbs ≤ Y ∧
      2*((coord z).2.2 - (center (L a z)).2.2).natAbs ≤ Z) :
    Chart A (C a) (L a) (restricted a B) X Y Z where
  coord := coord
  center := center
  unique := by
    intro z hz w hw hL hx
    funext i
    rw [rep z hz i, rep w hw i, hL, hx]
  reduce := fun z hz => reduction a z u (B (coord z)) (L a z) (rep z hz)
  size := width

/-- Four-variable specialization. The absolute values of the signed prime
coefficients and of the original positions are at most 2P and 2M. -/
theorem count_four (A : Finset Vec4) (G : Finset ℕ) (a u : Vec4) (B : Vec → Vec4)
    (coord : Vec4 → Vec) (center : ℤ → Vec) {M P T E R j k X Y Z : ℕ}
    (ha : ∀ i, (a i).natAbs ≤ 2*P) (hz' : ∀ z ∈ A, ∀ i, (z i).natAbs ≤ 2*M)
    (hT : 64*M*P^3 ≤ T) (hg : G.card ≤ T)
    (he : E ≠ 0) (hj : 0 < j) (hr : T ≤ R^j) (hk : T ≤ 2^k)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hX : X ≤ T) (hY : Y ≤ T) (hZ : Z ≤ T)
    (rep : ∀ z ∈ A, ∀ i, z i = L a z * u i + B (coord z) i)
    (width : ∀ z ∈ A, 2*((coord z).1 - (center (L a z)).1).natAbs ≤ X ∧
      2*((coord z).2.1 - (center (L a z)).2.1).natAbs ≤ Y ∧
      2*((coord z).2.2 - (center (L a z)).2.2).natAbs ≤ Z)
    (geo : ∀ r : ℕ, r.Prime → ¬ r ∣ E → r ≤ T → Nonempty (PlaneData (restricted a B) r)) :
    (((A ×ˢ G).filter fun q => C a q.1 + (q.2 : ℤ)^2 * L a q.1 = 0).card : ℝ) ≤
    3 * (8*(maxTau T:ℝ)^4) * ((maxTau T:ℝ) *
      (4 * ((X:ℝ)*Y*Z) * ((maxTau ((E*T)^j):ℝ) * ((R : ℝ)+1)) * (k+1)
        + 4 * (T : ℝ)^2)) :=
  proposition_three A G (C a) (L a) (restricted a B) hg
    (fun z hz₀ => (prime_scale ha (hz' z hz₀)).trans hT)
    he hj hr hk hx hy hz hX hY hZ (chart rep width) geo

end Quartic.Four
