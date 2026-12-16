import Q484.Signed.SigmaPullbackDegree
import Q484.Signed.SigmaConstantTerm
namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing

noncomputable def sigmaKernelConstant {K : Type*} [Field K] [DecidableEq K]
    {E : WeierstrassCurve K} [E.IsElliptic]
    (kernel : AddSubgroup E.toAffine.Point) [Fintype kernel] [DecidablePred (· ∈ kernel)]
    (l : K) (source target : PowerSeries K) : K :=
  -2 * l ^ 2 * constantCoeff target + 2 * (Fintype.card kernel : K) * constantCoeff source -
  2 * ∑ T ∈ (Finset.univ : Finset kernel).erase 0,
    (constantCoeff source - sigmaPointX (T : E.toAffine.Point))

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
theorem sigma_kernel_constant [E.IsElliptic] {V : Type*}
    (expand : V → E.toAffine.Point → PowerSeries K) (cst : K → V)
    (regular_constant : ∀ rational : V, (∀ P, X ^ 2 ∣ expand rational P) → ∃ c, rational = cst c)
    (rational : V) (hexpand : expand rational = expansion) (horigin : ∀ c, expand (cst c) 0 = X ^ 2 * C c)
    {l : K} {source target N L : PowerSeries K} (num : N = sigmaNumerator (Finset.univ.erase 0) l (fun T : kernel => sigmaPointX (T : E.toAffine.Point)) source)
    (hl : l ≠ 0)
    (hL : L = -C ((2 * Fintype.card kernel - 2 : ℕ) : K) + X * (derivative N * N⁻¹))
    (atZero : 2 * (-(1 + (C l * X) ^ 2 * subst (C l * X) target)) -
      2 * (Fintype.card kernel : PowerSeries K) * (-(1 + X ^ 2 * source)) -
      (X * derivative L - L) = expansion 0)
    : rational = cst (sigmaKernelConstant kernel l source target) := by
  classical
  have hs : ∀ P, sigmaFunctionOrder infty P scalar = 1 := by
    intro P
    by_cases hz : P = 0
    · simpa [sigmaFunctionOrder, hz] using hscalar
    · rw [sigmaFunctionOrder, dif_neg hz]
      exact congrArg Multiplicative.ofAdd
        (sigmaRationalOrder_unit _ (sigmaPrimeAt P hz) scalar c hvalue hunit)
  have hn : ∀ P : E.toAffine.Point, P ≠ 0 → ∀ T : E.toAffine.Point, T ≠ 0 →
      sigmaIdealCount (sigmaPointIdeal P) (sigmaPointIdeal T) = if P = T then 1 else 0 := by
    intro P _ T hT
    rw [sigmaIdealCount_prime _ _ (sigma_point_ideal_ne T) (sigma_point_ideal_prime hT)]
    by_cases h : P = T
    · subst T
      simp
    · simp [h, (sigma_point_ideal_injective.ne h)]
  have hx := sigma_isogeny_hfactor kernel (sigmaFunctionOrder infty) factor
    (fun P => sigmaIdealCount (sigmaPointIdeal P))
    (fun P _ I J hi hj => sigmaIdealCount_mul _ I J hi hj) hn (by
      intro P hP T hT
      have ht : (T : E.toAffine.Point) ≠ 0 := fun h => hT (Subtype.ext h)
      rw [sigmaFunctionOrder, dif_neg hP, sigmaRationalOrder_algebraMap _ _ _ _ (hfactor T hT),
        ← sigmaXIdeal_span (T : E.toAffine.Point) ht]
      exact sigmaPrimeAt_x P T hP ht) (by simpa [sigmaFunctionOrder] using hinfty)
  have ho := sigma_product_order kernel 0 (sigmaFunctionOrder infty 0) scalar factor (hs 0) (hx 0)
  have hcard : 0 < Fintype.card kernel := Fintype.card_pos
  have horder :
      (sigmaFunctionOrder infty 0 (scalar ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0, factor T)).toAdd =
        ((0 : ℕ) : ℤ) - ((2 * Fintype.card kernel - 2 : ℕ) : ℤ) := by
    rw [ho]
    simp
    omega
  have hu : constantCoeff N ≠ 0 := by
    rw [num]
    simp [sigmaNumerator,hl]
  obtain ⟨L',hL',hdPole⟩ := sigma_pole_expansion 0 (2 * Fintype.card kernel - 2) N hu
  have hd' : X * derivative L' - L' = X * derivative L - L := by
    rw [hdPole,sigma_origin_difference hL]
    simp only [Nat.cast_zero, zero_sub, map_neg, neg_neg]
    ring
  have hconst : ∃ d, rational = cst d := by
    refine sigma_regular_constant kernel (sigmaFunctionOrder infty) scalar factor hs hx
      expansion ?_ expand cst regular_constant rational hexpand
    intro P
    by_cases hP : P = 0
    · subst P
      refine ⟨0,2 * Fintype.card kernel - 2,N,L',1 + (C l * X) ^ 2 * subst (C l * X) target,
        1 + X ^ 2 * source,C l ^ 2 * subst (C l * X) target,source,hu,horder,hL',?_,?_,?_⟩
      · simp
        ring
      · simp
      · rw [hd',← atZero,map_natCast]
        ring
    · exact hlocal P hP
  obtain ⟨d, hdconst⟩ := hconst
  rw [← hexpand, hdconst, horigin] at atZero
  have hd := sigma_constant_term (Finset.univ.erase 0) (fun T : kernel => sigmaPointX (T : E.toAffine.Point)) hl num hL atZero
  exact hdconst.trans (congrArg cst hd)

end Q484.Signed
