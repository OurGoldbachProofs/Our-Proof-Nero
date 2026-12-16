import Q484.Signed.SigmaEllipticDisc


namespace Q484.Signed
open PowerSeries Filter Topology

variable {K M : Type*} [NormedField K] [CharZero K] [CompleteSpace K] [DecidableEq K] {E : WeierstrassCurve K} [CommGroup M]
    (kernel : AddSubgroup E.toAffine.Point) [Fintype kernel] [DecidablePred (· ∈ kernel)]
    (ord : E.toAffine.Point → M →* Multiplicative ℤ) (scalar : M) (factor : kernel → M)
    (hscalar : ∀ P, ord P scalar = 1)
    (valuation : E.toAffine.Point → Ideal E.toAffine.CoordinateRing → ℤ)
    (ha : ∀ P, P ≠ 0 → ∀ I J, I ≠ ⊥ → J ≠ ⊥ →
      valuation P (I * J) = valuation P I + valuation P J)
    (hn : ∀ P, P ≠ 0 → ∀ T : E.toAffine.Point, T ≠ 0 →
      valuation P (sigmaPointIdeal T) = if P = T then 1 else 0)
    (hc : ∀ P, P ≠ 0 → ∀ T : kernel, T ≠ 0 →
      (ord P (factor T)).toAdd = valuation P (sigmaXIdeal (T : E.toAffine.Point)))
    (hinfty : ∀ T : kernel, T ≠ 0 → (ord 0 (factor T)).toAdd = -2)
    (expansion : E.toAffine.Point → PowerSeries K)
    (hlocal : ∀ P, P ≠ 0 → ∃ (a b : ℕ) (u L xf xi vf vi : PowerSeries K),
      constantCoeff u ≠ 0 ∧
      (ord P (scalar ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0, factor T)).toAdd =
        (a : ℤ) - b ∧
      L * (X ^ a * u) * X ^ b =
        X * (derivative (X ^ a * u) * X ^ b - (X ^ a * u) * derivative (X ^ b)) ∧
      xf = C (if P ∈ kernel then 1 else 0) + X ^ 2 * vf ∧
      xi = C (if P = 0 then 1 else 0) + X ^ 2 * vi ∧
      expansion P = -2 * xf + 2 * C (Fintype.card kernel : K) * xi - (X * derivative L - L))


include hscalar ha hn hc hinfty hlocal in
theorem sigma_affine_disc [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V H : Type*} [AddCommGroup H] [Module K H]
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
  have hfactor := sigma_isogeny_hfactor kernel ord factor valuation ha hn hc hinfty
  have ho := sigma_product_order kernel 0 (ord 0) scalar factor (hscalar 0) (hfactor 0)
  have hcard : 0 < Fintype.card kernel := Fintype.card_pos
  have horder :
      (ord 0 (scalar ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0, factor T)).toAdd =
        ((0 : ℕ) : ℤ) - ((2 * Fintype.card kernel - 2 : ℕ) : ℤ) := by
    rw [ho]
    simp
    omega
  have hu : constantCoeff N ≠ 0 := by
    rw [num]
    simp [sigmaNumerator,hl]
  obtain ⟨L',hL',hd⟩ := sigma_pole_expansion 0 (2 * Fintype.card kernel - 2) N hu
  have hd' : X * derivative L' - L' = X * derivative L - L := by
    rw [hd,sigma_origin_difference hL]
    simp only [Nat.cast_zero, zero_sub, map_neg, neg_neg]
    ring
  refine sigma_elliptic_disc kernel ord scalar factor hscalar valuation ha hn hc hinfty
    expansion ?_ p expand cst regular_constant rational hexpand horigin cl hω hp hdeg hcl
    hclassOrigin h1 h3 h1' h3' hsource htarget num hl hL atZero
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

end Q484.Signed
