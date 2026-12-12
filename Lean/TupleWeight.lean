import FourthDiff
import Mathlib.Order.Interval.Finset.Nat

/-! The exact number of shifted equal sums attached to each ordered tuple.
Each interval can be empty when the shift is too large. -/
set_option autoImplicit false
open Finset
namespace Quartic.Tuple
open Quartic.FourthDiff

def weight (M : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) (g : ℕ) : ℕ :=
  (((Icc 1 (M-g*p.1.1) ×ˢ Icc 1 (M-g*p.1.2)) ×ˢ
    (Icc 1 (M-g*p.2.1) ×ˢ Icc 1 (M-g*p.2.2))).filter fun x =>
    Q (g*p.1.1) x.1.1 + Q (g*p.1.2) x.1.2 =
    Q (g*p.2.1) x.2.1 + Q (g*p.2.2) x.2.2).card

end Quartic.Tuple
