import Q484.Signed.SigmaInvariantLogActual
import Q484.Signed.SigmaGeometricVelo

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_invariant_velo
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)
    (hw : sigmaInvariantForm K x y =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine)) :
    let source := (sigma_formal_chart_exists E h1 h3).choose
    let target := (sigma_formal_chart_exists E' h1' h3').choose
    ∀ P : E.toAffine.Point, f P ≠ 0 →
      (veloA f.ker (veloConstant f.ker (sigmaKernelConstant f.ker (l : K) source target))).eval
        (sigmaPointX P) / (veloB f.ker (l : K)).eval (sigmaPointX P) = sigmaPointX (f P) := by
  intro source target
  intro P hp
  cases P with
  | zero => exact (hp (map_zero f)).elim
  | some a b h =>
    exact sigma_velo_point f.ker h1 h3 (sigmaKernelConstant f.ker (l : K) source target)
      (l : K) a b (sigmaPointX (f (Point.some a b h))) l.ne_zero h
      (cm_velo_avoid f (Point.some a b h) hp)
      (sigma_invariant_log_actual f l h1 h3 h1' h3' A x y ev hw a b h hp)

end Q484.Signed
