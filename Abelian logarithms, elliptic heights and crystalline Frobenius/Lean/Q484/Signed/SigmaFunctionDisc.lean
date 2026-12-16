import Q484.Signed.SigmaDedekindDisc
import Q484.Signed.SigmaPrimeCount
import Q484.Signed.SigmaRationalOrder

namespace Q484.Signed
open PowerSeries Filter Topology
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing

noncomputable def sigmaFunctionOrder {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve.Affine F} [IsDedekindDomain W.CoordinateRing]
    (infty : W.FunctionFieldˣ →* Multiplicative ℤ) (P : W.Point) :
    W.FunctionFieldˣ →* Multiplicative ℤ :=
  if h : P = 0 then infty else sigmaRationalOrder W.FunctionField (sigmaPrimeAt P h)

theorem sigmaXIdeal_span {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    (T : W.Point) (h : T ≠ 0) :
    sigmaXIdeal T = Ideal.span {XClass W (sigmaPointX T)} := by
  cases T with
  | zero => exact (h rfl).elim
  | some x y ht => rfl

variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K] [DecidableEq K]
    {E : WeierstrassCurve K} [IsDedekindDomain E.toAffine.CoordinateRing]
    (kernel : AddSubgroup E.toAffine.Point) [Fintype kernel] [DecidablePred (· ∈ kernel)]
    (infty : E.toAffine.FunctionFieldˣ →* Multiplicative ℤ)
    (scalar : E.toAffine.FunctionFieldˣ) (factor : kernel → E.toAffine.FunctionFieldˣ)
    (c : E.toAffine.CoordinateRing) (hunit : IsUnit c)
    (hvalue : (scalar : E.toAffine.FunctionField) =
      algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField c)
    (hscalar : infty scalar = 1)
    (hfactor : ∀ T : kernel, T ≠ 0 → (factor T : E.toAffine.FunctionField) =
      algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
        (XClass E.toAffine (sigmaPointX (T : E.toAffine.Point))))
    (hinfty : ∀ T : kernel, T ≠ 0 → (infty (factor T)).toAdd = -2)
    (expansion : E.toAffine.Point → PowerSeries K)
    (hlocal : ∀ P, P ≠ 0 → ∃ (a b : ℕ) (u L xf xi vf vi : PowerSeries K),
      constantCoeff u ≠ 0 ∧
      (sigmaFunctionOrder infty P (scalar ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0, factor T)).toAdd =
        (a : ℤ) - b ∧
      L * (X ^ a * u) * X ^ b =
        X * (derivative (X ^ a * u) * X ^ b - (X ^ a * u) * derivative (X ^ b)) ∧
      xf = C (if P ∈ kernel then 1 else 0) + X ^ 2 * vf ∧
      xi = C (if P = 0 then 1 else 0) + X ^ 2 * vi ∧
      expansion P = -2 * xf + 2 * C (Fintype.card kernel : K) * xi - (X * derivative L - L))


include hscalar hunit hvalue hfactor hinfty hlocal in
theorem sigma_function_disc [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V H : Type*} [AddCommGroup H] [Module K H]
    (expand : V → E.toAffine.Point → PowerSeries K) (cst : K → V)
    (regular_constant : ∀ rational : V, (∀ P, X ^ 2 ∣ expand rational P) → ∃ c, rational = cst c)
    (rational : V) (hexpand : expand rational = expansion) (horigin : ∀ c, expand (cst c) 0 = X ^ 2 * C c)
    (cl : V → H) {ω η xf : H} {l v μ : K}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hdeg : l * v = Fintype.card kernel)
    (hcl : ∀ c, cl (cst c) = c • ω)
    (hclassOrigin : cl rational = (-2 * l ^ 2) • xf + (2 * (Fintype.card kernel : K)) • η)
    {source target N L : PowerSeries K}
    {E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic] (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (hsource : SigmaFormalChart E source) (htarget : SigmaFormalChart E' target)
    (num : N = sigmaNumerator (Finset.univ.erase 0) l (fun T : kernel => sigmaPointX (T : E.toAffine.Point)) source)
    (hl : l ≠ 0)
    (hL : L = -C ((2 * Fintype.card kernel - 2 : ℕ) : K) + X * (derivative N * N⁻¹))
    (atZero : 2 * (-(1 + (C l * X) ^ 2 * subst (C l * X) target)) -
      2 * (Fintype.card kernel : PowerSeries K) * (-(1 + X ^ 2 * source)) -
      (X * derivative L - L) = expansion 0) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∃ (P : E.toAffine.Point) (Q : E'.toAffine.Point) (S s : K),
      hsource.atPoint x P ∧ htarget.atPoint (l * x) Q ∧
      SeriesValue (l * x) (bernardiSeries target) S ∧ SeriesValue x (bernardiSeries source) s ∧
      ‖S - l * x‖ < ‖l * x‖ ∧ ‖s - x‖ < ‖x‖ ∧
      S ^ 2 = (l ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0,
        (sigmaPointX P - sigmaPointX (T : E.toAffine.Point))) * s ^ (2 * Fintype.card kernel) *
        NormedSpace.exp (-l * μ * x ^ 2) ∧
      ‖NormedSpace.exp (-l * μ * x ^ 2) - 1‖ < 1 := by
  classical
  refine sigma_dedekind_disc kernel (sigmaFunctionOrder infty) scalar factor ?_ ?_ ?_
    expansion hlocal p expand cst regular_constant rational hexpand horigin cl hω hp hdeg
    hcl hclassOrigin h1 h3 h1' h3' hsource htarget num hl hL atZero
  · intro P
    by_cases hz : P = 0
    · simpa [sigmaFunctionOrder, hz] using hscalar
    · rw [sigmaFunctionOrder, dif_neg hz]
      exact congrArg Multiplicative.ofAdd
        (sigmaRationalOrder_unit _ (sigmaPrimeAt P hz) scalar c hvalue hunit)
  · intro P hP T hT
    have ht : (T : E.toAffine.Point) ≠ 0 := fun h => hT (Subtype.ext h)
    rw [sigmaFunctionOrder, dif_neg hP, sigmaRationalOrder_algebraMap _ _ _ _ (hfactor T hT),
      ← sigmaXIdeal_span (T : E.toAffine.Point) ht]
    exact sigmaPrimeAt_x P T hP ht
  · simpa [sigmaFunctionOrder] using hinfty

end Q484.Signed
