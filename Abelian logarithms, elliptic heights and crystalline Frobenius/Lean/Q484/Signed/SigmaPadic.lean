import Q484.Signed.SigmaIsogeny
import Q484.Signed.SigmaExpRadius
import Q484.Signed.SigmaBernardiEven
import Q484.Signed.SigmaProduct

namespace Q484.Signed
open PowerSeries

variable {K A M : Type*} [NormedField K] [CharZero K] [CompleteSpace K] [AddCommGroup A] [DecidableEq A] [CommGroup M]
    (kernel : AddSubgroup A) [Fintype kernel] [DecidablePred (· ∈ kernel)]
    (ord : A → M →* Multiplicative ℤ) (scalar : M) (factor : kernel → M)
    (hscalar : ∀ P, ord P scalar = 1)
    (hfactor : ∀ P, ∀ T : kernel, T ≠ 0 → (ord P (factor T)).toAdd =
      (if P = (T : A) then (1 : ℤ) else 0) +
      (if P = -(T : A) then 1 else 0) - 2 * (if P = 0 then 1 else 0))
    (expansion : A → PowerSeries K)
    (hlocal : ∀ P, ∃ (a b : ℕ) (u L xf xi vf vi : PowerSeries K),
      constantCoeff u ≠ 0 ∧
      (ord P (scalar ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0, factor T)).toAdd =
        (a : ℤ) - b ∧
      L * (X ^ a * u) * X ^ b =
        X * (derivative (X ^ a * u) * X ^ b - (X ^ a * u) * derivative (X ^ b)) ∧
      xf = C (if P ∈ kernel then 1 else 0) + X ^ 2 * vf ∧
      xi = C (if P = 0 then 1 else 0) + X ^ 2 * vi ∧
      expansion P = -2 * xf + 2 * C (Fintype.card kernel : K) * xi - (X * derivative L - L))


include hscalar hfactor hlocal in
theorem sigma_padic (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V H : Type*} [AddCommGroup H] [Module K H]
    (expand : V → A → PowerSeries K) (cst : K → V)
    (regular_constant : ∀ rational : V, (∀ P, X ^ 2 ∣ expand rational P) → ∃ c, rational = cst c)
    (rational : V) (hexpand : expand rational = expansion) (horigin : ∀ c, expand (cst c) 0 = X ^ 2 * C c)
    (cl : V → H) {ω η xf : H} {l v μ : K}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hdeg : l * v = Fintype.card kernel)
    (hcl : ∀ c, cl (cst c) = c • ω)
    (hclassOrigin : cl rational = (-2 * l ^ 2) • xf + (2 * (Fintype.card kernel : K)) • η)
    {source target N B L : PowerSeries K}
    (hsource : sigmaEven source) (htarget : sigmaEven target)
    (hN : sigmaEven N) (hcN : constantCoeff N = l ^ 2)
    (he : B * X ^ (2 * Fintype.card kernel - 2) =
      N * bernardiSeries source ^ (2 * Fintype.card kernel)) (hl : l ≠ 0)
    (hL : L = -C ((2 * Fintype.card kernel - 2 : ℕ) : K) + X * (derivative N * N⁻¹))
    (atZero : 2 * (-(1 + (C l * X) ^ 2 * subst (C l * X) target)) -
      2 * (Fintype.card kernel : PowerSeries K) * (-(1 + X ^ 2 * source)) -
      (X * derivative L - L) = expansion 0)
    {x S R s : K} (hx : x ≠ 0)
    (hS : SeriesValue x (subst (C l * X) (bernardiSeries target)) S)
    (hs : SeriesValue x (bernardiSeries source) s)
    (hr : SeriesValue x N (R * x ^ (2 * Fintype.card kernel - 2)))
    (small : (p : ℝ) * ‖-l * μ * x ^ 2‖ < 1 / 2) :
    S ^ 2 = R * s ^ (2 * Fintype.card kernel) * NormedSpace.exp (-l * μ * x ^ 2) ∧
    ‖NormedSpace.exp (-l * μ * x ^ 2) - 1‖ < 1 := by
  obtain ⟨f,hF,hf,hcf⟩ := bernardi_scaled_factor htarget l
  obtain ⟨g,hG,hg,hcg⟩ := bernardi_series_factor hsource
  obtain ⟨hSq,hB⟩ := sigma_product_values hx he hr hs hS
  have scale : -2 * l * μ * x ^ 2 / 2 = -l * μ * x ^ 2 := by ring
  obtain ⟨hu,hunit⟩ := sigmaExp_radius p (-2 * l * μ) x (by rw [scale]; exact small)
  rw [scale] at hunit
  refine ⟨?_, hunit⟩
  exact sigma_isogeny kernel ord scalar factor hscalar hfactor expansion hlocal
    expand cst regular_constant rational hexpand horigin cl hω hp hdeg hcl hclassOrigin
    hF hG hf hg hcf hcg hN hcN rfl Fintype.card_pos he hl (bernardi_scaled_curvature target l)
    (bernardi_series_curvature source) hL atZero hSq.1 hB.1 hu hB.2

end Q484.Signed
