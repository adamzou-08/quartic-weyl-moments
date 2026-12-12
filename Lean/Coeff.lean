import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Cast.Basic

set_option autoImplicit false

namespace Quartic.Tuple

/-- Signed coefficients associated to an ordered pair of prime pairs. -/
def coeff (p : (ℕ × ℕ) × (ℕ × ℕ)) : Fin 4 → ℤ :=
  ![(p.1.1 : ℤ), (p.1.2 : ℤ), -(p.2.1 : ℤ), -(p.2.2 : ℤ)]

end Quartic.Tuple
