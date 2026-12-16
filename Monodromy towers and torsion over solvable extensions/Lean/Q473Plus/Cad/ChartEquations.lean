import Q473Plus.Cad.LogAnalytic
import Q473Plus.Cad.LogChart

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {k A G E : Type*} [NontriviallyNormedField k] [CompleteSpace k] [CharZero k]
  [NormedRing A] [NormedAlgebra k A] [CompleteSpace A] [FiniteDimensional k A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace k E]

theorem chart_equations (hr : 0 < (expSeries k A).radius) (ρ : G →* Aˣ)
    (H : Subgroup G) (hh : logChartAtOne k ρ (fun g => matrixLog hr (ρ g : A)) H)
    (f : E → G) (z : E) (hc : ContinuousAt f z)
    (ha : AnalyticAt k (fun x => (ρ (f x) : A)) z) (hz : f z ∈ H) :
    ∃ F : E → A, AnalyticAt k F z ∧ ∀ᶠ x in 𝓝 z, f x ∈ H ↔ F x = 0 := by
  let M := curveSpace k ρ H
  obtain ⟨q, hq⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  let P := (M.subtype.comp q).toContinuousLinearMap
  have hP (v : A) : v ∈ M ↔ v - P v = 0 := by
    rw [sub_eq_zero]
    constructor
    · intro hv
      exact congrArg Subtype.val (LinearMap.congr_fun hq (⟨v, hv⟩ : M)).symm
    · intro h
      rw [h]
      exact (q v).property
  let u := fun x => (ρ ((f z)⁻¹ * f x) : A)
  have hu : AnalyticAt k u z := by
    simp only [u, map_mul, Units.val_mul]
    exact analyticAt_const.mul ha
  have hl : AnalyticAt k (matrixLog hr) (u z) := by
    simpa [u] using analytic_matrixLog hr
  have hd := hl.comp hu
  refine ⟨fun x => matrixLog hr (u x) - P (matrixLog hr (u x)),
    hd.sub ((P.analyticAt _).comp hd), ?_⟩
  have ht : Tendsto (fun x => (f z)⁻¹ * f x) (𝓝 z) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (f z)⁻¹)).mul hc.tendsto
  filter_upwards [ht.eventually hh] with x hx
  refine Iff.trans ?_ (hx.trans (hP _))
  exact ⟨fun h => H.mul_mem (H.inv_mem hz) h, fun h => by simpa using H.mul_mem hz h⟩

end Q473Plus.Cad
