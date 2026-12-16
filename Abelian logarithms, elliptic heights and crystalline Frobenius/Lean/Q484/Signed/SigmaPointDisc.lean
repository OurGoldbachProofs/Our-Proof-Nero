import Q484.Signed.SigmaKernelDisc
import Q484.Signed.SigmaFiniteOrder
import Q484.Signed.SigmaChartRegular

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine

noncomputable def sigmaPointX {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} :
    W.Point → K
  | .zero => 0
  | .some x _ _ => x

variable {K M : Type*} [NormedField K] [CharZero K] [CompleteSpace K] [DecidableEq K] {W : WeierstrassCurve.Affine K} [CommGroup M]
    (kernel : AddSubgroup W.Point) [Fintype kernel] [DecidablePred (· ∈ kernel)]
    (ord : W.Point → M →* Multiplicative ℤ) (scalar : M) (factor : kernel → M)
    (hscalar : ∀ P, ord P scalar = 1)
    (valuation : W.Point → Ideal W.CoordinateRing → ℤ)
    (ha : ∀ P, P ≠ 0 → ∀ I J, I ≠ ⊥ → J ≠ ⊥ →
      valuation P (I * J) = valuation P I + valuation P J)
    (hn : ∀ P, P ≠ 0 → ∀ T : W.Point, T ≠ 0 →
      valuation P (sigmaPointIdeal T) = if P = T then 1 else 0)
    (hc : ∀ P, P ≠ 0 → ∀ T : kernel, T ≠ 0 →
      (ord P (factor T)).toAdd = valuation P (sigmaXIdeal (T : W.Point)))
    (hinfty : ∀ T : kernel, T ≠ 0 → (ord 0 (factor T)).toAdd = -2)
    (expansion : W.Point → PowerSeries K)
    (hlocal : ∀ P, ∃ (a b : ℕ) (u L xf xi vf vi : PowerSeries K),
      constantCoeff u ≠ 0 ∧
      (ord P (scalar ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0, factor T)).toAdd =
        (a : ℤ) - b ∧
      L * (X ^ a * u) * X ^ b =
        X * (derivative (X ^ a * u) * X ^ b - (X ^ a * u) * derivative (X ^ b)) ∧
      xf = C (if P ∈ kernel then 1 else 0) + X ^ 2 * vf ∧
      xi = C (if P = 0 then 1 else 0) + X ^ 2 * vi ∧
      expansion P = -2 * xf + 2 * C (Fintype.card kernel : K) * xi - (X * derivative L - L))


include hscalar ha hn hc hinfty hlocal in
theorem sigma_point_disc [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V H : Type*} [AddCommGroup H] [Module K H]
    (expand : V → W.Point → PowerSeries K) (cst : K → V)
    (regular_constant : ∀ rational : V, (∀ P, X ^ 2 ∣ expand rational P) → ∃ c, rational = cst c)
    (rational : V) (hexpand : expand rational = expansion) (horigin : ∀ c, expand (cst c) 0 = X ^ 2 * C c)
    (cl : V → H) {ω η xf : H} {l v μ : K}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hdeg : l * v = Fintype.card kernel)
    (hcl : ∀ c, cl (cst c) = c • ω)
    (hclassOrigin : cl rational = (-2 * l ^ 2) • xf + (2 * (Fintype.card kernel : K)) • η)
    {source target N L : PowerSeries K}
    (hsource : sigmaEven source) (htarget : sigmaEven target)
    (num : N = sigmaNumerator (Finset.univ.erase 0) l (fun T : kernel => sigmaPointX (T : W.Point)) source)
    (hl : l ≠ 0)
    (hL : L = -C ((2 * Fintype.card kernel - 2 : ℕ) : K) + X * (derivative N * N⁻¹))
    (atZero : 2 * (-(1 + (C l * X) ^ 2 * subst (C l * X) target)) -
      2 * (Fintype.card kernel : PowerSeries K) * (-(1 + X ^ 2 * source)) -
      (X * derivative L - L) = expansion 0)
    {A₁ B₁ A₂ B₂ : ℝ}
    (bs : ∀ i, ‖coeff i source‖ ≤ A₁ * B₁ ^ i)
    (bt : ∀ i, ‖coeff i target‖ ≤ A₂ * B₂ ^ i)
    (hb : 0 ≤ B₁) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∃ S s a : K,
      SeriesValue (l * x) (bernardiSeries target) S ∧
      SeriesValue x (bernardiSeries source) s ∧
      SeriesValue x source a ∧
      ‖S - l * x‖ < ‖l * x‖ ∧ ‖s - x‖ < ‖x‖ ∧
      S ^ 2 = (l ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0,
        ((x⁻¹) ^ 2 + a - sigmaPointX (T : W.Point))) * s ^ (2 * Fintype.card kernel) *
        NormedSpace.exp (-l * μ * x ^ 2) ∧
      ‖NormedSpace.exp (-l * μ * x ^ 2) - 1‖ < 1 := by
  have hfactor := sigma_isogeny_hfactor kernel ord factor valuation ha hn hc hinfty
  exact sigma_kernel_disc kernel ord scalar factor hscalar hfactor expansion hlocal p
    expand cst regular_constant rational hexpand horigin cl hω hp hdeg hcl hclassOrigin
    hsource htarget (fun T : kernel => sigmaPointX (T : W.Point)) num hl hL atZero bs bt hb

end Q484.Signed
