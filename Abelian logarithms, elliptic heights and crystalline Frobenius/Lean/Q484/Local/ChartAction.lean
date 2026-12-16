import Q484.Local.ChartAddition
import Q484.Local.ChartHom
import Q484.Local.GeneratedRadius

namespace Q484.Local

variable {K R σ : Type*} [NormedField K] [CommRing R] [Algebra K R]
  [CompleteSpace K] [CharZero K]

/-- Both evaluations are genuine algebra homomorphisms. Absolute
convergence at the shifted chart point is supplied by chart stability. -/
theorem chartHom_add (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (X : σ → R) (w : σ → ℝ)
    (gen : ∀ f : R, ∃ P : MvPolynomial σ K, MvPolynomial.aeval X P = f)
    (D : R →+ R) (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b)
    {B : ℝ} (hb : 0 ≤ B)
    (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B))
    (ev : R →ₐ[K] K) (he : ∀ i, ‖ev (X i)‖ ≤ w i)
    (x y : K) (hx : B * p * ‖x‖ < 1) (hy : B * p * ‖y‖ < 1)
    (ay : ∀ f, Summable (fun n : ℕ => ‖ev (D^[n] f) * (n.factorial : K)⁻¹ * y ^ n‖))
    (ax : ∀ f, Summable (fun n : ℕ =>
      ‖chartHom D constants leib ev y ay (D^[n] f) * (n.factorial : K)⁻¹ * x ^ n‖))
    (axy : ∀ f, Summable (fun n : ℕ =>
      ‖ev (D^[n] f) * (n.factorial : K)⁻¹ * (x+y) ^ n‖)) :
    chartHom D constants leib (chartHom D constants leib ev y ay) x ax =
      chartHom D constants leib ev (x+y) axy := by
  apply AlgHom.ext
  intro f
  obtain ⟨P, hP⟩ := gen f
  obtain ⟨s, hs⟩ := generatedChartBound X w P
  rw [hP] at hs
  have growth (n : ℕ) : ‖ev (D^[n] f)‖ ≤ s * B ^ n :=
    chartBound_eval ultra ev he (chartBound_iterate D constants leib hb dx hs n)
  exact chartTranslationAdd D ev f x y (chartDoubleSummable D ev f x y
    (chartBound_nonneg (fun i => (norm_nonneg _).trans (he i)) hs)
    hb (Nat.cast_nonneg p) growth (local_inverse_factorial_le p K) hx hy)

end Q484.Local
