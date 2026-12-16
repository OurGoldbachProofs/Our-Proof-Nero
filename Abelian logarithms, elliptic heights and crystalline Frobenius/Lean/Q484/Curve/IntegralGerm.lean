import Q484.Curve.IntegralReparam

namespace Q484.Curve
open Filter Topology

theorem integral_germ {L E : Type*} [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [NormedAddCommGroup E] [NormedSpace L E] [CompleteSpace E]
    {f g : L → E} (hf : AnalyticAt L f 0) (he : f =ᶠ[𝓝 0] g) :
    AnalyticAt L g 0 ∧ localIntegralTaylor f = localIntegralTaylor g :=
  ⟨hf.congr he,localIntegralTaylor_congr he⟩

end Q484.Curve
