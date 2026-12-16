import Q484.Signed.SigmaCanonical
import Q484.Signed.SigmaRationalPull

namespace Q484.Signed
open Q484.Crystal WeierstrassCurve.Affine Filter
variable {K : Type*} [Field K] [DecidableEq K]

theorem sigma_short_rational {U : Type*} [Field U] [Algebra K U]
    {V : WeierstrassCurve.Affine K} [V.IsElliptic] [Infinite V.Point]
    {W : WeierstrassCurve K} [W.IsElliptic]
    [DecidableEq V.FunctionField] (A : TraceAtlas V)
    (f : V.Point →+ W.toAffine.Point) [Finite f.ker]
    (x y : V.FunctionField) (a : V.FunctionField →ₐ[K] U)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords W.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords W.toAffine (f P) true) :
    a y ^ 2 = a x ^ 3 + algebraMap K U W.a₂ * a x ^ 2 +
      algebraMap K U W.a₄ * a x + algebraMap K U W.a₆ := by
  have h : ∀ᶠ P : V.Point in cofinite, f P ≠ 0 :=
    (trace_kernel_cofinite f).eventually (show ∀ᶠ Q : W.toAffine.Point in cofinite, Q ≠ 0 from
      eventually_cofinite.mpr (by simp))
  have he := trace_rational_equation W A.F A.regular x y (by
    filter_upwards [ev,h] with P hv hn
    rw [hv.1,hv.2]
    generalize f P = Q at hn ⊢
    cases Q with
    | zero => exact (hn rfl).elim
    | some i j hp => exact (equation_iff ..).mp hp.1)
  simpa only [h1,h3,map_zero,zero_mul,add_zero,map_pow,map_add,map_mul,a.commutes]
    using congrArg a he

omit [DecidableEq K] in
theorem sigma_short_scale {U : Type*} [Field U] [Algebra K U]
    (W : WeierstrassCurve K) (x y : U) (a : U →ₐ[K] LaurentSeries K) (l : Kˣ)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (he : (W.map (algebraMap K U)).toAffine.Equation x y) :
    sigmaLaurentScale l (a y) ^ 2 = sigmaLaurentScale l (a x) ^ 3 +
      algebraMap K (LaurentSeries K) W.a₂ * sigmaLaurentScale l (a x) ^ 2 +
      algebraMap K (LaurentSeries K) W.a₄ * sigmaLaurentScale l (a x) +
      algebraMap K (LaurentSeries K) W.a₆ := by
  rw [equation_iff] at he
  have e := congrArg (sigmaLaurentScale l) (congrArg a he)
  simpa only [WeierstrassCurve.map,h1,h3,map_zero,zero_mul,add_zero,map_pow,map_add,
    map_mul,a.commutes,sigma_scale_constant] using e

end Q484.Signed
