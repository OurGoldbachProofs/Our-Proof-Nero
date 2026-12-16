import Q484.FourierCut.ComplexJets
import Q484.FourierCut.Thickening
import Q484.FourierCut.Radius
import Q484.FourierCut.Holomorphic
import Q484.FourierCut.Coefficients
import Q484.Arch.GridLocalization

namespace Q484.FourierCut

open Matrix UnitAddTorus Q484.Arch

/-- A single continuous periodic extension supplies every original chart
jet on the interior and all the Fourier bounds, before choosing a grid. -/
theorem chart_fourier_data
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
      (∀ u, 0 < shellRadius u →
        ‖mFourierCoeff g u‖ ≤ (2 : ℝ) ^ H *
          (((q : ℝ) / ρ + 2 * q / η) / (shellRadius u : ℝ)) ^ q) ∧
      ∀ x, 3 * η ≤ Metric.infDist x Ωᶜ → ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
        HasSum (fun u => mFourierCoeff g u * realPhase x u *
          ∏ i, complexSymbol v axisFrequency u i ^ k i / ((k i).factorial : ℂ))
          (holoMultiDeriv v k (G x) (fun j => (x j : ℂ)) / ∏ i, ((k i).factorial : ℂ)) := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let r := η / (2 * q)
  have hr : 0 < r := by unfold r; positivity
  have hq : (q : ℝ) * r ≤ η / 2 := le_of_eq (by unfold r; field_simp)
  have hrad : 1 / r = 2 * q / η := by rw [one_div, show r = η / (2 * q) from rfl, inv_div]
  obtain ⟨hc, hb, han, hgerm⟩ := thickening_chart_inputs G hρ hthick
  obtain ⟨g, he, hcoeff, hdec⟩ :=
    chart_coefficients hη hr hq hρ hδ (by positivity : 0 ≤ (2 : ℝ) ^ H) hu hc hb han
  simp only [hrad] at hdec
  refine ⟨g, hcoeff, hdec, ?_⟩
  intro x hx k hk
  have heq : realLift g =ᶠ[nhds x] F := he x hx
  obtain ⟨hg, hg'⟩ := hgerm x (by linarith)
  rw [← complexMultiDeriv_eq_holo v k (x := x) hg,
    ← complexMultiDeriv_congr v k (heq.trans hg')]
  exact complex_torus_jet hl ha (by positivity : 0 ≤ (q : ℝ) / ρ + 2 * q / η)
    hcut cost hB hd g.continuous v hK hdir hdec k hk x

end Q484.FourierCut
