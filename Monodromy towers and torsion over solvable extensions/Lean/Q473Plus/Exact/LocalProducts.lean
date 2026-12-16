import Q473Plus.Cad.MatrixLog

namespace Q473Plus.Exact
open Q473Plus.Cad NormedSpace Filter Topology
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem pairNeighborhood {E : Type*} [TopologicalSpace E] [Zero E]
    (Q : E → E → Prop) (ev : ∀ᶠ z in 𝓝 ((0,0) : E × E), Q z.1 z.2) :
    ∃ U ∈ 𝓝 (0 : E), ∀ x ∈ U, ∀ y ∈ U, Q x y := by
  rw [nhds_prod_eq] at ev
  obtain ⟨S,hS,T,hT,sub⟩ := Filter.mem_prod_iff.mp ev
  exact ⟨S ∩ T,inter_mem hS hT,fun x hx y hy => sub (show (x,y) ∈ S ×ˢ T from ⟨hx.1,hy.2⟩)⟩

theorem smallProducts {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
    {Y : Type*} [Monoid Y] [TopologicalSpace Y] [ContinuousMul Y]
    (f : E → Y) (he : Tendsto f (𝓝 0) (𝓝 1)) (Q : Y → Prop)
    (hq : ∀ᶠ y in 𝓝 (1 : Y), Q y) :
    ∃ U ∈ 𝓝 (0 : E), ∀ x ∈ U, ∀ y ∈ U,
      Q (f x * f y) ∧ Q (f x * f y * f (-x) * f (-y)) := by
  apply pairNeighborhood
  have a : Tendsto (fun z : E × E => z.1) (𝓝 (0,0)) (𝓝 0) := continuous_fst.tendsto _
  have b : Tendsto (fun z : E × E => z.2) (𝓝 (0,0)) (𝓝 0) := continuous_snd.tendsto _
  have an := a.neg
  have bn := b.neg
  rw [neg_zero] at an bn
  have c := (he.comp a).mul (he.comp b)
  rw [one_mul] at c
  have d := (c.mul (he.comp an)).mul (he.comp bn)
  rw [one_mul,one_mul] at d
  exact (c.eventually hq).and (d.eventually hq)

theorem localProducts (hr : 0 < (expSeries ℚ_[p] A).radius) :
    ∃ U ∈ 𝓝 (0 : A), ∀ x ∈ U, ∀ y ∈ U,
      exp (matrixLog hr (exp x * exp y)) = exp x * exp y ∧
      exp (matrixLog hr (exp x * exp y * exp (-x) * exp (-y))) =
        exp x * exp y * exp (-x) * exp (-y) := by
  have he : Tendsto (exp : A → A) (𝓝 0) (𝓝 1) := by
    simpa only [exp_zero] using (exp_strict hr).continuousAt.tendsto
  exact smallProducts exp he (fun y => exp (matrixLog hr y) = y) (exp_matrixLog hr)

end Q473Plus.Exact
