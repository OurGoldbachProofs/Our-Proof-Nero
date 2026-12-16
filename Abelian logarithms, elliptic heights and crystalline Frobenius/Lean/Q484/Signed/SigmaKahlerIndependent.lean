import Q484.Signed.SigmaKahlerDisc
import Q484.Signed.SigmaPrimitiveConstant
namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing

open KaehlerDifferential
universe u

open Q484.Crystal
open HahnSeries in

theorem sigma_differential_independent {K U P : Type*} [Field K] [CharZero K] [Field U]
    [Algebra K U] [Zero P] (E : WeierstrassCurve K)
    (F : P → U →ₐ[K] LaurentSeries K) (u w : U)
    (ou : (F 0 u).order = -2) (ow : (F 0 w).order = -3)
    (src : w^2 + algebraMap K U E.a₁*u*w + algebraMap K U E.a₃*w =
      u^3 + algebraMap K U E.a₂*u^2 + algebraMap K U E.a₄*u + algebraMap K U E.a₆)
    (affine : traceAffineValuations F (Algebra.adjoin K ({u,w} : Set U)))
    (ω : KaehlerDifferential K U) (δ : Derivation K U U) (hδ : ∀ a : U, D K U a = δ a • ω)
    (hd : ∀ q (z : U) (j : ℤ), (F q (δ z)).coeff (j-1) = (j : K) * (F q z).coeff j) :
    LinearIndependent K ![sigmaDifferentialClass ω 1, sigmaDifferentialClass ω u] := by
  have hn : ω ≠ 0 := by
    intro h
    have hz : δ u = 0 := by rw [← δ.liftKaehlerDifferential_comp_D u, hδ, h, smul_zero, map_zero]
    have h0 := hd 0 u (F 0 u).order
    rw [hz, map_zero, coeff_zero] at h0
    have hne : ((F 0 u).order : K) ≠ 0 := by rw [ou]; norm_num
    have hf := coeff_order_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hne)
    rw [hf,HahnSeries.order_zero] at ou
    omega
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fin.sum_univ_two] at hc
  change c 0 • sigmaDifferentialClass ω 1 + c 1 • sigmaDifferentialClass ω u = 0 at hc
  unfold sigmaDifferentialClass at hc
  rw [← map_smul, ← map_smul, ← map_add, one_smul, ← algebraMap_smul U (c 0),
    ← smul_assoc (c 1) u ω, ← add_smul] at hc
  obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
  change D K U z = (algebraMap K U (c 0) + c 1 • u) • ω at hz
  rw [hδ] at hz
  have he := sub_eq_zero.mp ((smul_eq_zero.mp ((sub_smul _ _ _).trans
    (sub_eq_zero.mpr hz))).resolve_right hn)
  obtain ⟨d,rfl⟩ := sigma_primitive_constant E F u w ou ow src affine δ hd z (c 0) (c 1) he
  rw [Derivation.map_algebraMap] at he
  have h1 : c 1 = 0 := by
    by_contra hb
    have e : u = algebraMap K U ((c 1)⁻¹ * -c 0) := by
      have ee : c 1 • u = -algebraMap K U (c 0) := by rw [eq_neg_iff_add_eq_zero, add_comm, ← he]
      rw [map_mul, map_neg, ← ee, ← Algebra.smul_def, inv_smul_smul₀ hb]
    rw [e, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at ou
    have ho := (trace_order_regular ((F 0) (algebraMap K U ((c 1)⁻¹ * -c 0)))).mpr (by
      rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
      intro i hi
      exact coeff_single_of_ne (by omega))
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at ho
    omega
  rw [h1, zero_smul, add_zero] at he
  have h0 : c 0 = 0 := (algebraMap K U).injective (he.symm.trans (map_zero _).symm)
  intro i
  fin_cases i
  · exact h0
  · exact h1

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
theorem sigma_function_disc_of_laurent_derivative [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V : Type*}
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
  have hind := sigma_differential_independent E F u w ou ow src affine ω δ hδ hder
  exact sigma_function_disc_of_kahler kernel infty scalar factor c hunit hvalue hscalar hfactor
    hinfty expansion hlocal p expand cst F u w ou ow src charts ι hi hc he rational hexpand
    ω ω' x' δ hδ den hω hpull hind hr
    h1 h3 h1' h3' hsource htarget num hl hL atZero f hmap

end Q484.Signed

