import Q484.Curve.StollHomRetract
import Q484.Curve.StollBinaryProduct
import Q484.Curve.StollEndExtend
import Q484.Curve.SigmaExponentialFinite
import Q484.Curve.SigmaComplementPolar
namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1600000

theorem stollHomFinite {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
    (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (period : ∀ P : AbelianVariety k, ∃ (n : ℕ) (b : Basis (Fin n) k
      (lieSpace P.variety P.origin)), Nonempty (SigmaExponential P b))
    (B Y : AbelianVariety k) : FiniteDimensional ℚ (stollHomSpace B Y) := by
  obtain ⟨P,i,j,r,q,mi,mj,mr,mq,hi,hj⟩ := stollBinaryProduct B Y
  obtain ⟨n,b,⟨E⟩⟩ := period P
  obtain ⟨ρ,deriv⟩ := sigmaBasisDifferential P b (sigmaMilneFiniteFlat P)
  letI := sigmaPeriodFiniteEnd P b ρ deriv
    (sigmaBasisFaithful K p P b ρ deriv) E.b E.stable (sigmaMilneFiniteFlat P)
  letI := stollEndExtend P
  exact stollHomRetract B Y P i j r q hi hj

end Q484.Curve
