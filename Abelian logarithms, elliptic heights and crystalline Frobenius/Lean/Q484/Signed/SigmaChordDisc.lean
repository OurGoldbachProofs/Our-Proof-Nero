import Q484.Signed.SigmaExpansionDisc
import Q484.Crystal.TraceExpansionPoint
namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing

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


set_option maxHeartbeats 1200000 in
include hscalar hunit hvalue hfactor hinfty hlocal in
theorem sigma_function_disc_of_chords [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V H : Type*} [AddCommGroup H] [Module K H]
    (expand : V → E.toAffine.Point → PowerSeries K) (cst : K → V)
    {U : Type*} [Field U] [Algebra K U]
    (F : E.toAffine.Point → U →ₐ[K] LaurentSeries K) (u w : U)
    (ou : (F 0 u).order = -2) (ow : (F 0 w).order = -3)
    (src : w^2 + algebraMap K U E.a₁*u*w + algebraMap K U E.a₃*w =
      u^3 + algebraMap K U E.a₂*u^2 + algebraMap K U E.a₄*u + algebraMap K U E.a₆)
    [IsAlgClosed K] [IsDedekindDomain (Algebra.adjoin K ({u,w} : Set U))]
    [IsFractionRing (Algebra.adjoin K ({u,w} : Set U)) U]
    (chords : ∀ x y : K, ∀ h : E.toAffine.Nonsingular x y,
      Q484.Crystal.chordEquations (E.map (algebraMap K (LaurentSeries K)))
        (F 0 u) (F 0 w) (algebraMap K (LaurentSeries K) x) (algebraMap K (LaurentSeries K) y)
        (F (Point.some x y h) u) (F (Point.some x y h) w))
    (ι : V → U) (hi : Function.Injective ι)
    (hc : ∀ c, ι (cst c) = algebraMap K U c)
    (he : ∀ x q, algebraMap (PowerSeries K) (LaurentSeries K) (expand x q) =
      algebraMap (PowerSeries K) (LaurentSeries K) (X ^ 2) * F q (ι x))
    (rational : V) (hexpand : expand rational = expansion)
    (cl : V → H) {ω η xf : H} {l v μ : K}
    (hp : l • xf = v • η + μ • ω) (hind : LinearIndependent K ![ω, η])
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
      (X * derivative L - L) = expansion 0)
    (f : E.toAffine.Point →+ E'.toAffine.Point)
    (hmap : ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      htarget.atPoint (l * z) (f P)) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∀ P, hsource.atPoint x P →
      ∃ Q : E'.toAffine.Point, Q = f P ∧ htarget.atPoint (l * x) Q ∧ ∃ S s : K,
      SeriesValue (l * x) (bernardiSeries target) S ∧ SeriesValue x (bernardiSeries source) s ∧
      ‖S - l * x‖ < ‖l * x‖ ∧ ‖s - x‖ < ‖x‖ ∧
      S ^ 2 = (l ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0,
        (sigmaPointX P - sigmaPointX (T : E.toAffine.Point))) * s ^ (2 * Fintype.card kernel) *
        NormedSpace.exp (-l * μ * x ^ 2) ∧
      ‖NormedSpace.exp (-l * μ * x ^ 2) - 1‖ < 1 := by
  have eq (P : E.toAffine.Point) :
      (E.map (algebraMap K (LaurentSeries K))).toAffine.Equation (F P u) (F P w) := by
    rw [equation_iff]
    have e := congrArg (F P) src
    simp only [map_add, map_mul, map_pow, AlgHom.commutes] at e
    exact e
  have charts (x y : K) (h : E.toAffine.Nonsingular x y) :
      Q484.Crystal.traceExpansion (F (Point.some x y h) u) x ∧
      Q484.Crystal.traceExpansion (F (Point.some x y h) w) y :=
    Q484.Crystal.trace_expansion_chord E.toAffine (AlgHom.id K (LaurentSeries K))
      (F 0 u) (F 0 w) x y (F (Point.some x y h) u) (F (Point.some x y h) w)
      ou ow (eq 0) h.1 (eq (Point.some x y h)) (chords x y h)
  exact sigma_function_disc_of_expansions kernel infty scalar factor c hunit hvalue hscalar hfactor
    hinfty expansion hlocal p expand cst F u w ou ow src charts ι hi hc he rational hexpand
    cl hp hind hcl hclassOrigin h1 h3 h1' h3' hsource htarget num hl hL atZero f hmap

end Q484.Signed
