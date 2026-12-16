import Q484.Arch.TraceBasis

namespace Q484.Projection

open MvPolynomial
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {R B K L ι : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [Field K] [Field L] [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L]
  [Algebra R K] [IsFractionRing R K] [Algebra B L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R B L]
  [Fintype ι] [DecidableEq ι]

theorem regular_trace_data (b : Module.Basis ι K L) (w : ι → B)
    (hw : ∀ i, algebraMap B L (w i) = b i) :
    ∃ A : Matrix ι ι R, A.det ≠ 0 ∧
      (algebraMap R K).mapMatrix A = Algebra.traceMatrix K b ∧
      ∀ y : B, ∃ v : ι → R, ∀ i,
        algebraMap R K (v i) = Algebra.trace K L (b i * algebraMap B L y) := by
  have hreg (y : B) : IsIntegral R (algebraMap B L y) :=
    (Algebra.IsIntegral.isIntegral (R := R) y).map (IsScalarTower.toAlgHom R B L)
  have hb (i : ι) : IsIntegral R (b i) := (hw i) ▸ hreg (w i)
  obtain ⟨A, _, hA, _, hd, _⟩ := Q484.Arch.traceBasis_regular b 0 R hb isIntegral_zero
  refine ⟨A, hd, hA, fun y => ?_⟩
  obtain ⟨_, v, _, hv, _⟩ := Q484.Arch.traceBasis_regular b _ R hb (hreg y)
  exact ⟨v, hv⟩

end Q484.Projection
