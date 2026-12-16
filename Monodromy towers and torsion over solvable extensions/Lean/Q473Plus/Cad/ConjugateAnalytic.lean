import Q473Plus.Cad.ChartEquations

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {k A G E : Type*} [NontriviallyNormedField k] [CompleteSpace k] [CharZero k]
  [NormedRing A] [NormedAlgebra k A] [CompleteSpace A] [FiniteDimensional k A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace k E]

theorem conjugate_equations (hr : 0 < (expSeries k A).radius) (ρ : G →* Aˣ)
    (H : Subgroup G) (hh : logChartAtOne k ρ (fun g => matrixLog hr (ρ g : A)) H)
    (φ : E → G) (z : E) (hc : ContinuousAt φ z)
    (ha : AnalyticAt k (fun x => (ρ (φ x) : A)) z) (g γ : G)
    (hz : (φ z * g)⁻¹ * γ * (φ z * g) ∈ H) :
    ∃ F : E → A, AnalyticAt k F z ∧
      ∀ᶠ x in 𝓝 z, (φ x * g)⁻¹ * γ * (φ x * g) ∈ H ↔ F x = 0 := by
  let ψ := fun x => φ x * g
  have hp : ContinuousAt ψ z := hc.mul continuousAt_const
  have hm : AnalyticAt k (fun x => (ρ (ψ x) : A)) z := by
    simp only [ψ, map_mul, Units.val_mul]
    exact ha.mul analyticAt_const
  have hi : AnalyticAt k (fun x => (ρ ((ψ x)⁻¹) : A)) z := by
    have hu : AnalyticAt k (Ring.inverse : A → A) (ρ (ψ z) : A) :=
      analyticAt_inverse (𝕜 := k) (ρ (ψ z))
    have hv : AnalyticAt k (fun x => Ring.inverse (ρ (ψ x) : A)) z :=
      AnalyticAt.comp (f := fun x => (ρ (ψ x) : A)) hu hm
    simpa only [Ring.inverse_unit, map_inv] using hv
  refine chart_equations hr ρ H hh (fun x => (ψ x)⁻¹ * γ * ψ x) z
    ((hp.inv.mul continuousAt_const).mul hp) ?_ hz
  simp only [map_mul, Units.val_mul]
  exact (hi.mul analyticAt_const).mul hm

end Q473Plus.Cad
