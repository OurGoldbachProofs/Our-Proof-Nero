import Q473Plus.Cad.ParameterBox
import Q473Plus.Cad.ConjugateInterior

open MeasureTheory Set Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  [SecondCountableTopology ℚ_[p]] {G A : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableMul₂ G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]

theorem padic_interior (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (hemb : IsEmbedding (fun g => (ρ g : A))) (H : Subgroup G)
    (hH : IsCompact (H : Set G)) (γ : G)
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (ν : Measure ℚ_[p]) [NullSingletonClass ν] [SigmaFinite ν]
    [∀ n : ℕ, Measure.IsAddLeftInvariant (Measure.pi (fun _ : Fin n => ν))]
    [∀ n : ℕ, Measure.IsOpenPosMeasure (Measure.pi (fun _ : Fin n => ν))]
    (hpos : μ {x : G | x⁻¹ * γ * x ∈ H} ≠ 0) :
    (interior {x : G | x⁻¹ * γ * x ∈ H}).Nonempty := by
  obtain ⟨n, φ, Q, hq, hu, hn, hc, ho, ha⟩ := parameter_box hr ρ hemb
  exact conjugate_interior hr ρ hemb H hH γ μ ν Q hq hu
    (hu.measure_pos (Measure.pi (fun _ : Fin n => ν)) hn).ne'
    φ hc.measurable hc.continuousOn ho ha hpos

end Q473Plus.Cad
