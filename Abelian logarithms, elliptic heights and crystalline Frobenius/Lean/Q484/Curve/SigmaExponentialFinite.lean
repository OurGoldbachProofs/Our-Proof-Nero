import Q484.Curve.SigmaExponential
import Q484.Curve.SigmaPeriodFiniteEnd
import Q484.Curve.SigmaBasisFaithful
import Q484.Rank.ComplexPadic

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj Matrix
set_option maxHeartbeats 1600000

theorem SigmaExponential.finiteEnd {F : Type} [Field F] [CharZero F] [Algebra F ℂ] {d : ℕ}
    [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    {A : AbelianVariety F} {basis : Basis (Fin d) F (lieSpace A.variety A.origin)}
    (E : SigmaExponential A basis) (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (ff : A.MilneFiniteFlat) : Module.Finite ℤ ↥(fieldEndRing A F) := by
  letI := embedding.toAlgebra
  obtain ⟨ρ,deriv⟩ := sigmaBasisDifferential A basis ff
  exact sigmaPeriodFiniteEnd A basis ρ deriv
    (sigmaBasisFaithful (PadicComplex p) p A basis ρ deriv) E.b E.stable ff

end Q484.Curve
