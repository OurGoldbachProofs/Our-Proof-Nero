import Q484.Mixed.AnalyticDisk
import Q484.Mixed.SmallDisk
import Q484.Mixed.UnitDisk

namespace Q484.Mixed
open NormedSpace Filter Topology

theorem good_exp_disk {F : Type*} [NontriviallyNormedField F] [CharZero F]
    [CompleteSpace F] [IsUltrametricDist F]
    (hr : 0 < (expSeries F F).radius) (hc : ContinuousAt (exp : F → F) 0)
    {U : Set F} (hu : U ∈ 𝓝 0) (hi : Set.InjOn exp U)
    (ho : ∀ V ∈ 𝓝 (0 : F), exp '' V ∈ 𝓝 (1 : F))
    {V : Set F} (hv : V ∈ 𝓝 0) :
    ∃ D : AddSubgroup F, (↑D : Set F) ∈ 𝓝 0 ∧ (↑D : Set F) ⊆ V ∧
      ∃ hD : ∀ x : D, ‖(x : F)‖ₑ < (expSeries F F).radius,
        Function.Injective (analyticDiskExp D hD) ∧
        (∀ d, ‖((analyticDiskExp D hD d).toMul : F)‖ = 1) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ y : F, ‖y - 1‖ < ε →
          ∃ d, ((analyticDiskExp D hD d).toMul : F) = y := by
  have hb : Metric.eball (0 : F) (expSeries F F).radius ∈ 𝓝 (0 : F) :=
    Metric.eball_mem_nhds _ hr
  obtain ⟨D, hd, h⟩ := small_disk
    (inter_mem hv (inter_mem hu (inter_mem hb (unit_disk exp exp_zero hc))))
  have hD : ∀ x : D, ‖(x : F)‖ₑ < (expSeries F F).radius := by
    intro x
    simpa only [Metric.mem_eball, edist_zero_right] using (h x.property).2.2.1
  refine ⟨D,hd,fun _ hx => (h hx).1,hD,?_,fun d => (h d.property).2.2.2,?_⟩
  · intro x y he
    apply Subtype.ext
    apply hi (h x.property).2.1 (h y.property).2.1
    exact congrArg (fun z : Additive Fˣ => (z.toMul : F)) he
  · obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (ho _ hd)
    refine ⟨ε,hε,?_⟩
    intro y hy
    obtain ⟨x,hx,he⟩ := hs (show y ∈ Metric.ball (1 : F) ε by
      rwa [Metric.mem_ball, dist_eq_norm])
    exact ⟨⟨x,hx⟩,he⟩

end Q484.Mixed
