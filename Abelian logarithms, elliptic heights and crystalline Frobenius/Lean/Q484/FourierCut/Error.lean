import Q484.FourierCut.Data

namespace Q484.FourierCut

open UnitAddTorus Q484.Arch

/-- One finite Fourier polynomial approximates all normalized jets
through order J simultaneously throughout the retained region. -/
theorem chart_retained_error
    {d L H q J B : ℕ} {K η ρ δ : ℝ}
    {Ω : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℂ}
    (hη : 0 < η)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (G : (Fin d → ℝ) → (Fin d → ℂ) → ℂ)
    (hthick : ∀ x, η < Metric.infDist x Ωᶜ →
      AnalyticOnNhd ℂ (G x) (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
      (∀ z ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ‖G x z‖ ≤ (2 : ℝ) ^ H) ∧
      F =ᶠ[nhds x] (fun y => G x (fun j => (y j : ℂ))))

    (hl : 0 < L)
    (ha : 1 ≤ K) (hcut : 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ q) (hd : J + d < q)
    (v : Fin d → Fin d → ℂ) (hK : 2 * Real.pi ≤ K)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K)
    : ∃ g : C(UnitAddTorus (Fin d), ℂ),
      (∀ u, ‖mFourierCoeff g u‖ ≤ (2 : ℝ) ^ H) ∧
      ∀ x, 3 * η ≤ Metric.infDist x Ωᶜ → ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
        ‖holoMultiDeriv v k (G x) (fun j => (x j : ℂ)) / (∏ i, ((k i).factorial : ℂ)) -
          (∑ u ∈ retainedModes d L, mFourierCoeff g u * realPhase x u *
            ∏ i, complexSymbol v axisFrequency u i ^ k i / ((k i).factorial : ℂ))‖ ≤
          (1 / 2 : ℝ) ^ q := by
  obtain ⟨g, hcoeff, hdec, hs⟩ :=
    chart_fourier_data hη hρ hδ hu G hthick hl ha hcut cost hB hd v hK hdir
  refine ⟨g, hcoeff, ?_⟩
  intro x hx k hk
  have hC : 0 ≤ (q : ℝ) / ρ + 2 * q / η := by positivity
  apply retained_error hl (zero_le_one.trans ha) hC hcut cost hB hd _ (hs x hx k hk)
  intro h u hu'
  have hp : 0 < shellRadius u :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_freqShell.mp hu').1
  rw [norm_mul, norm_mul, norm_realPhase, mul_one]
  refine (mul_le_mul_of_nonneg_right (hdec u hp) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (shellJet_coeff hu' ha _ (norm_complexSymbol hdir u) k hk) (by positivity)

end Q484.FourierCut
