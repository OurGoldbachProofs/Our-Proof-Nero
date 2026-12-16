import Q473Plus.Cad.ChartPositive
import Q473Plus.Cad.ConjugateAnalytic
import Q473Plus.Cad.MatrixChart

open MeasureTheory Set Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  [SecondCountableTopology ℚ_[p]] {G A : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]

theorem conjugate_interior (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (hemb : IsEmbedding (fun g => (ρ g : A))) (H : Subgroup G)
    (hH : IsCompact (H : Set G)) (γ : G)
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (ν : Measure ℚ_[p]) [NullSingletonClass ν] [SigmaFinite ν]
    {n : ℕ} [Measure.IsAddLeftInvariant (Measure.pi (fun _ : Fin n => ν))]
    (Q : Set (Fin n → ℚ_[p])) (hq : IsCompact Q) (hqo : IsOpen Q)
    (hp : Measure.pi (fun _ : Fin n => ν) Q ≠ 0)
    (φ : (Fin n → ℚ_[p]) → G) (hm : Measurable φ) (hc : ContinuousOn φ Q)
    (ho : ∀ W ⊆ Q, IsOpen W → IsOpen (φ '' W))
    (ha : ∀ z ∈ Q, AnalyticAt ℚ_[p] (fun x => (ρ (φ x) : A)) z)
    (hpos : μ {x : G | x⁻¹ * γ * x ∈ H} ≠ 0) :
    (interior {x : G | x⁻¹ * γ * x ∈ H}).Nonempty := by
  haveI : T2Space G := hemb.t2Space
  refine positive_analytic_interior (A := A) μ ν Q hq hqo hp φ hm hc ho _
    (hH.isClosed.preimage (show Continuous (fun x : G => x⁻¹ * γ * x) by fun_prop)) hpos ?_
  intro g z hz hmem
  exact conjugate_equations hr ρ H (matrix_chart hr ρ hemb H hH) φ z
    (hc.continuousAt (hqo.mem_nhds hz)) (ha z hz) g γ hmem

end Q473Plus.Cad
