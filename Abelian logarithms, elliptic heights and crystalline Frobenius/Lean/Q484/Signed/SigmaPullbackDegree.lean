import Q484.Signed.SigmaGroupDisc
import Q484.Signed.SigmaPointUnique
namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing

theorem sigma_class_degree {K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    {ω η xf : H} {l v μ n c : K} (hind : LinearIndependent K ![ω, η])
    (hp : l • xf = v • η + μ • ω)
    (hc : c • ω = (-2 * l ^ 2) • xf + (2 * n) • η) :
    l * v = n ∧ c = -2 * l * μ := by
  have he : ∑ i : Fin 2, (![c - -2 * l * μ, 2 * (l * v - n)] : Fin 2 → K) i •
      (![ω, η] : Fin 2 → H) i = 0 := by
    rw [Fin.sum_univ_two]
    change (c - -2 * l * μ) • ω + (2 * (l * v - n)) • η = 0
    rw [sub_smul, hc, show -2 * l ^ 2 = (-2 * l) * l by ring, mul_smul (-2 * l) l xf, hp]
    module
  have hz := Fintype.linearIndependent_iff.mp hind _ he
  have hn : 2 * (l * v - n) = 0 := hz 1
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (by norm_num)),
    sub_eq_zero.mp (hz 0)⟩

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
theorem sigma_function_disc_of_independent [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V H : Type*} [AddCommGroup H] [Module K H]
    (expand : V → E.toAffine.Point → PowerSeries K) (cst : K → V)
    (regular_constant : ∀ rational : V, (∀ P, X ^ 2 ∣ expand rational P) → ∃ c, rational = cst c)
    (rational : V) (hexpand : expand rational = expansion) (horigin : ∀ c, expand (cst c) 0 = X ^ 2 * C c)
    (cl : V → H) {ω η xf : H} {l v μ : K}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hind : LinearIndependent K ![ω, η])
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
  have hc := hclassOrigin
  rw [hdconst, hcl] at hc
  have hdeg := (sigma_class_degree hind hp hc).1
  exact sigma_function_disc_at_image kernel infty scalar factor c hunit hvalue hscalar hfactor
    hinfty expansion hlocal p expand cst regular_constant rational hexpand horigin cl hω hp hdeg
    hcl hclassOrigin h1 h3 h1' h3' hsource htarget num hl hL atZero f hmap

end Q484.Signed
