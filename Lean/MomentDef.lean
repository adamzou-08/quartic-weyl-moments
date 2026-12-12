import FourierIntegral

/-! Ordinary unweighted eighth moment on (0,1]. -/
set_option autoImplicit false
open MeasureTheory
namespace Quartic.Lift

noncomputable def I8 (M : ℕ) : ℝ :=
  ∫ a, ‖WeylShift.F M a‖^8 ∂FourierIntegral.circle

end Quartic.Lift
