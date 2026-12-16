import Q484.Signed.SigmaKahlerIndependent
import Q484.Signed.SigmaKernelConstant
import Q484.Signed.SigmaExplicitPull
namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential
open WeierstrassCurve.Affine.CoordinateRing
universe u

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [DecidableEq K]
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
theorem sigma_function_disc_of_kernel [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V : Type*}
    (expand : V → E.toAffine.Point → PowerSeries K) (cst : K → V)
    {U : Type u} [Field U] [Algebra K U]
    (F : E.toAffine.Point → U →ₐ[K] LaurentSeries K) (u w : U)
    (ou : (F 0 u).order = -2) (ow : (F 0 w).order = -3)
    (src : w^2 + algebraMap K U E.a₁*u*w + algebraMap K U E.a₃*w =
      u^3 + algebraMap K U E.a₂*u^2 + algebraMap K U E.a₄*u + algebraMap K U E.a₆)
    [IsAlgClosed K] [IsDedekindDomain (Algebra.adjoin K ({u,w} : Set U))]
    [IsFractionRing (Algebra.adjoin K ({u,w} : Set U)) U]
    (charts : ∀ x y : K, ∀ h : E.toAffine.Nonsingular x y,
      Q484.Crystal.traceExpansion (F (Point.some x y h) u) x ∧
      Q484.Crystal.traceExpansion (F (Point.some x y h) w) y)
    (ι : V → U) (hi : Function.Injective ι)
    (hc : ∀ c, ι (cst c) = algebraMap K U c)
    (he : ∀ x q, algebraMap (PowerSeries K) (LaurentSeries K) (expand x q) =
      algebraMap (PowerSeries K) (LaurentSeries K) (X ^ 2) * F q (ι x))
    (rational : V) (hexpand : expand rational = expansion)
    {A : Type u} [Field A] [Algebra K A] [Algebra A U] [IsScalarTower K A U]
    (ω : KaehlerDifferential K U) (ω' : KaehlerDifferential K A) (x' : A) (δ : Derivation K U U)
    (hδ : ∀ a : U, D K U a = δ a • ω) (den : Uˣ) {l : K}
    (hω : KaehlerDifferential.map K K A U ω' = l • ω)
    (hder : ∀ q (z : U) (j : ℤ), (F q (δ z)).coeff (j-1) = (j : K) * (F q z).coeff j)
    (hr : ι rational = (-2 * l ^ 2) • algebraMap A U x' + (2 * (Fintype.card kernel : K)) • u -
      δ (δ (den : U) / (den : U)))
    {source target N L : PowerSeries K}
    {E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic] (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (hsource : SigmaFormalChart E source) (htarget : SigmaFormalChart E' target)
    (num : N = sigmaNumerator (Finset.univ.erase 0) l (fun T : kernel => sigmaPointX (T : E.toAffine.Point)) source)
    (hl : l ≠ 0)
    (hL : L = -C ((2 * Fintype.card kernel - 2 : ℕ) : K) + X * (derivative N * N⁻¹))
    (atZero : 2 * (-(1 + (C l * X) ^ 2 * subst (C l * X) target)) -
      2 * (Fintype.card kernel : PowerSeries K) * (-(1 + X ^ 2 * source)) -
      (X * derivative L - L) = expansion 0)
    (f : E.toAffine.Point →+ E'.toAffine.Point)
    (hmap : ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      htarget.atPoint (l * z) (f P)) :
    let μ := -(sigmaKernelConstant kernel l source target / (2*l))
    formsRestrict K A U (sigmaDifferentialClass ω' x') =
      ((Fintype.card kernel : K) / l) • sigmaDifferentialClass ω u + μ • sigmaDifferentialClass ω 1 ∧
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∀ P, hsource.atPoint x P →
      ∃ Q : E'.toAffine.Point, Q = f P ∧ htarget.atPoint (l * x) Q ∧ ∃ S s : K,
      SeriesValue (l * x) (bernardiSeries target) S ∧ SeriesValue x (bernardiSeries source) s ∧
      ‖S - l * x‖ < ‖l * x‖ ∧ ‖s - x‖ < ‖x‖ ∧
      S ^ 2 = (l ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0,
        (sigmaPointX P - sigmaPointX (T : E.toAffine.Point))) * s ^ (2 * Fintype.card kernel) *
        NormedSpace.exp (-l * μ * x ^ 2) ∧
      ‖NormedSpace.exp (-l * μ * x ^ 2) - 1‖ < 1 := by
  let R := Algebra.adjoin K ({u,w} : Set U)
  let x₀ : R := ⟨u, Algebra.subset_adjoin (by simp)⟩
  let y₀ : R := ⟨w, Algebra.subset_adjoin (by simp)⟩
  have affine := Q484.Crystal.trace_curve_valuations E.toAffine F R x₀ y₀ rfl src charts
  have regular := sigma_regular_curve E F u w ou ow src affine ι hi expand cst hc he
  have horigin (a : K) : expand (cst a) 0 = X ^ 2 * C a := by
    apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    rw [he, hc, AlgHom.commutes, map_mul]
    congr 1
  have hconst := sigma_kernel_constant kernel infty scalar factor c hunit hvalue hscalar hfactor
    hinfty expansion hlocal expand cst regular rational hexpand horigin num hl hL atZero
  have hclass := sigmaDifferentialClass_origin ω u (algebraMap A U x') _ (ι rational) l
      (Fintype.card kernel : K) hr ⟨_,hδ (δ (den : U) / (den : U))⟩
  rw [hconst,hc,sigmaDifferentialClass_const] at hclass
  have hpull := sigma_explicit_pull (x' := x') (x := u) hl hω hclass
  refine ⟨hpull, ?_⟩
  exact sigma_function_disc_of_laurent_derivative kernel infty scalar factor c hunit hvalue hscalar hfactor
    hinfty expansion hlocal p expand cst F u w ou ow src charts ι hi hc he rational hexpand
    ω ω' x' δ hδ den hω hpull hder hr
    h1 h3 h1' h3' hsource htarget num hl hL atZero f hmap

end Q484.Signed
