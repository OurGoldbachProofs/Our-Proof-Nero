import Q484.Signed.SigmaChordFamily
import Q484.Crystal.TraceLaurentOrigin

namespace Q484.Signed
open Q484.Crystal WeierstrassCurve.Affine PowerSeries
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart E v)

noncomputable def sigmaCanonical (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (d : SigmaFormalChart E v) : E.toAffine.Point → E.toAffine.FunctionField →ₐ[K] LaurentSeries K :=
  (sigma_function_chord_charts E h1 h3 d).choose

theorem sigmaCanonical_spec :
    let F := sigmaCanonical h1 h3 d
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine
    (F 0 x).order = -2 ∧ (F 0 y).order = -3 ∧
      (E.map (algebraMap K E.toAffine.FunctionField)).toAffine.Equation x y ∧
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F 0 x =
        algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v) ∧
      -(F 0 x) / F 0 y = algebraMap (PowerSeries K) (LaurentSeries K) d.t ∧
      ∀ i j : K, ∀ h : E.toAffine.Nonsingular i j,
        chordEquations (E.map (algebraMap K (LaurentSeries K))) (F 0 x) (F 0 y)
          (algebraMap K (LaurentSeries K) i) (algebraMap K (LaurentSeries K) j)
          (F (Point.some i j h) x) (F (Point.some i j h) y) ∧
        traceExpansion (F (Point.some i j h) x) i ∧ traceExpansion (F (Point.some i j h) y) j :=
  (sigma_function_chord_charts E h1 h3 d).choose_spec

end Q484.Signed
