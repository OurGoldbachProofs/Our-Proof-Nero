import Q484.Signed.SigmaExpansionDisc
import Q484.Crystal.KahlerRefine
namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing

open KaehlerDifferential
universe u

noncomputable def sigmaDifferentialClass {K : Type*} [Field K] {U : Type u} [Field U]
    [Algebra K U] (ω : KaehlerDifferential K U) (x : U) :=
  (LinearMap.range (D K U).toLinearMap).mkQ (x • ω)

theorem sigmaDifferentialClass_const {K : Type*} [Field K] {U : Type u} [Field U]
    [Algebra K U] (ω : KaehlerDifferential K U) (a : K) :
    sigmaDifferentialClass ω (algebraMap K U a) = a • sigmaDifferentialClass ω 1 := by
  unfold sigmaDifferentialClass
  rw [one_smul, algebraMap_smul, map_smul]

theorem sigmaDifferentialClass_pull {K : Type*} [Field K] {A U : Type u} [Field A] [Field U]
    [Algebra K A] [Algebra K U] [Algebra A U] [IsScalarTower K A U]
    {ω : KaehlerDifferential K U} {ω' : KaehlerDifferential K A} {l : K}
    (h : KaehlerDifferential.map K K A U ω' = l • ω) (x : A) :
    Q484.Crystal.formsRestrict K A U (sigmaDifferentialClass ω' x) =
      l • sigmaDifferentialClass ω (algebraMap A U x) := by
  change (LinearMap.range (D K U).toLinearMap).mkQ
    (KaehlerDifferential.map K K A U (x • ω')) = _
  rw [map_smul, h, ← algebraMap_smul U x, smul_comm (algebraMap A U x) l, map_smul]
  rfl

theorem sigmaDifferentialClass_origin {K : Type*} [Field K] {U : Type u} [Field U]
    [Algebra K U] (ω : KaehlerDifferential K U) (x y z r : U) (l n : K)
    (hr : r = (-2 * l ^ 2) • y + (2 * n) • x - z)
    (hz : ∃ b : U, D K U b = z • ω) :
    sigmaDifferentialClass ω r = (-2 * l ^ 2) • sigmaDifferentialClass ω y +
      (2 * n) • sigmaDifferentialClass ω x := by
  obtain ⟨b,hb⟩ := hz
  have hzero : (LinearMap.range (D K U).toLinearMap).mkQ (z • ω) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,hb⟩
  unfold sigmaDifferentialClass
  rw [hr, sub_smul, add_smul, smul_assoc, smul_assoc, map_sub, hzero,
    sub_zero, map_add, map_smul _ (-2 * l ^ 2), map_smul _ (2 * n)]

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
theorem sigma_function_disc_of_kahler [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V : Type*}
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
    (hδ : ∀ a : U, D K U a = δ a • ω) (den : Uˣ) {l v μ : K}
    (hω : KaehlerDifferential.map K K A U ω' = l • ω)
    (hpull : Q484.Crystal.formsRestrict K A U (sigmaDifferentialClass ω' x') =
      v • sigmaDifferentialClass ω u + μ • sigmaDifferentialClass ω 1)
    (hind : LinearIndependent K ![sigmaDifferentialClass ω 1, sigmaDifferentialClass ω u])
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
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∀ P, hsource.atPoint x P →
      ∃ Q : E'.toAffine.Point, Q = f P ∧ htarget.atPoint (l * x) Q ∧ ∃ S s : K,
      SeriesValue (l * x) (bernardiSeries target) S ∧ SeriesValue x (bernardiSeries source) s ∧
      ‖S - l * x‖ < ‖l * x‖ ∧ ‖s - x‖ < ‖x‖ ∧
      S ^ 2 = (l ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0,
        (sigmaPointX P - sigmaPointX (T : E.toAffine.Point))) * s ^ (2 * Fintype.card kernel) *
        NormedSpace.exp (-l * μ * x ^ 2) ∧
      ‖NormedSpace.exp (-l * μ * x ^ 2) - 1‖ < 1 := by
  rw [sigmaDifferentialClass_pull hω x'] at hpull
  exact sigma_function_disc_of_expansions kernel infty scalar factor c hunit hvalue hscalar hfactor
    hinfty expansion hlocal p expand cst F u w ou ow src charts ι hi hc he rational hexpand
    (fun a => sigmaDifferentialClass ω (ι a)) hpull hind
    (fun a => by rw [hc]; exact sigmaDifferentialClass_const ω a)
    (sigmaDifferentialClass_origin ω u (algebraMap A U x') _ (ι rational) l
      (Fintype.card kernel : K) hr ⟨_,hδ (δ (den : U) / (den : U))⟩)
    h1 h3 h1' h3' hsource htarget num hl hL atZero f hmap

end Q484.Signed

