import Q484.Local.ChartRadius

namespace Q484.Local

variable {K R σ : Type*} [NormedField K] [CommRing R] [Algebra K R]

theorem generatedChartBound (X : σ → R) (w : σ → ℝ)
    (P : MvPolynomial σ K) :
    ∃ s : ℝ, ChartBound (K := K) X w (MvPolynomial.aeval X P) s := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact ⟨_, .scalar a⟩
  | add P Q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    rw [map_add]
    exact ⟨_, hs.add ht⟩
  | mul_X P i hp =>
    obtain ⟨s, hs⟩ := hp
    rw [map_mul, MvPolynomial.aeval_X]
    exact ⟨_, hs.mul (.gen i)⟩

/-- A fixed derivation on a finitely generated algebra has a common growth
constant on the weighted chart, without choosing presentations at each point. -/
theorem generatedDerivativeBound [Fintype σ] (X : σ → R) (w : σ → ℝ)
    (hw : ∀ i, 0 < w i)
    (gen : ∀ f : R, ∃ P : MvPolynomial σ K, MvPolynomial.aeval X P = f)
    (D : R →+ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B) := by
  classical
  have h (i : σ) : ∃ s : ℝ, ChartBound (K := K) X w (D (X i)) s := by
    obtain ⟨P, hP⟩ := gen (D (X i))
    rw [← hP]
    exact generatedChartBound X w P
  choose s hs using h
  have hn (i : σ) := div_nonneg (chartBound_nonneg (fun j => (hw j).le) (hs i)) (hw i).le
  refine ⟨∑ i, s i / w i, Finset.sum_nonneg (fun i _ => hn i), fun i => ?_⟩
  apply (hs i).enlarge
  rw [mul_comm, ← div_le_iff₀ (hw i)]
  exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)

theorem generatedChartRadius (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [Fintype σ]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (X : σ → R) (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : R, ∃ P : MvPolynomial σ K, MvPolynomial.aeval X P = f)
    (D : R →+ R) (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leibniz : ∀ a b, D (a * b) = D a * b + a * D b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : R, ∃ s : ℝ,
      ∀ ev : R →ₐ[K] K, (∀ i, ‖ev (X i)‖ ≤ w i) →
      ∀ z : K, ‖z‖ < δ →
        Summable (fun n : ℕ => ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n) ∧
        ∀ n : ℕ, ‖ev (D^[n] f) * (n.factorial : K)⁻¹‖ * δ ^ n ≤ s := by
  obtain ⟨B, hb, dx⟩ := generatedDerivativeBound X w hw gen D
  obtain ⟨hr, h⟩ := padicChartRadius p ultra X w D constants leibniz hb dx
  refine ⟨_, hr, fun f => ?_⟩
  obtain ⟨P, hP⟩ := gen f
  obtain ⟨s, hs⟩ := generatedChartBound X w P
  rw [hP] at hs
  exact ⟨s, fun ev hx => h ev hx f s hs⟩

end Q484.Local
