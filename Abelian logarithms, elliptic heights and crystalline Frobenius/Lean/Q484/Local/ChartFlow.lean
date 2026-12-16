import Q484.Local.ChartAction
import Q484.Local.ChartStable

namespace Q484.Local

/-- On the bounded chart a single disk works for every point and for
both steps of the flow. No summability hypotheses are needed. -/
theorem generatedChartFlow (p : ℕ) [Fact p.Prime]
    {K R σ : Type*} [NormedField K] [CommRing R] [Algebra K R]
    [CompleteSpace K] [CharZero K] [NormedAlgebra ℚ_[p] K] [Fintype σ]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (X : σ → R) (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : R, ∃ P : MvPolynomial σ K, MvPolynomial.aeval X P = f)
    (D : R →+ R) (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ev : R →ₐ[K] K, (∀ i, ‖ev (X i)‖ ≤ w i) →
      ∀ x y : K, ‖x‖ < δ → ‖y‖ < δ →
      ∃ e : R →ₐ[K] K, (∀ i, ‖e (X i)‖ ≤ w i) ∧
        (∀ f, e f = ∑' n : ℕ, ev (D^[n] f) * (n.factorial : K)⁻¹ * y ^ n) ∧
        ∀ f, (∑' n : ℕ, e (D^[n] f) * (n.factorial : K)⁻¹ * x ^ n) =
          ∑' n : ℕ, ev (D^[n] f) * (n.factorial : K)⁻¹ * (x+y) ^ n := by
  obtain ⟨B, hb, dx⟩ := generatedDerivativeBound X w hw gen D
  obtain ⟨hr, bound⟩ := padicChartRadius p ultra X w D constants leib hb dx
  have absSeries (ev : R →ₐ[K] K) (he : ∀ i, ‖ev (X i)‖ ≤ w i)
      (z : K) (hz : ‖z‖ < 1 / (B * (p : ℝ) + 1)) (f : R) :
      Summable (fun n : ℕ => ‖ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n‖) := by
    obtain ⟨P, hP⟩ := gen f
    obtain ⟨s, hs⟩ := generatedChartBound X w P
    rw [hP] at hs
    exact chartAbsolute (fun n => ev (D^[n] f) * (n.factorial : K)⁻¹)
      z hz (bound ev he f s hs z hz).2
  have small (z : K) (hz : ‖z‖ < 1 / (B * (p : ℝ) + 1)) :
      B * (p : ℝ) * ‖z‖ < 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < B * (p : ℝ) + 1)).mp hz
    rw [mul_comm, add_mul, one_mul] at h
    linarith [norm_nonneg z]
  refine ⟨_, hr, fun ev he x y hx hy => ?_⟩
  have hy' := absSeries ev he y hy
  let e := chartHom D constants leib ev y hy'
  have he' : ∀ i, ‖e (X i)‖ ≤ w i :=
    chartGeneratorStable p ultra X w D constants leib hb dx ev he y hy
  refine ⟨e, he', fun _ => rfl, fun f => ?_⟩
  have hxy := (ultra x y).trans_lt (max_lt hx hy)
  exact DFunLike.congr_fun (chartHom_add p ultra X w gen D constants leib hb dx
    ev he x y (small x hx) (small y hy) hy' (absSeries e he' x hx)
      (absSeries ev he (x+y) hxy)) f

end Q484.Local

