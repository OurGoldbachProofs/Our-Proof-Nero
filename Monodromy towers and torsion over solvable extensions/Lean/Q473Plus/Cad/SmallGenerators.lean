import Q473Plus.Cad.MatrixChart

open Filter Topology NormedSpace Set

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem small_generators (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) :
    ∃ S : Finset G, IsOpen ((Subgroup.closure (S : Set G)).topologicalClosure : Set G) := by
  classical
  let L := fun g => matrixLog hr (ρ g : A)
  let V := {g : G | exp (L g) = (ρ g : A) ∧
    L g ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius}
  have ht : Tendsto (fun g => (ρ g : A)) (𝓝 1) (𝓝 1) := by
    simpa using he.continuous.tendsto 1
  have hv : V ∈ 𝓝 (1 : G) := (ht.eventually (exp_matrixLog hr)).and
    (((matrixLog_tendsto hr).comp ht).eventually (Metric.eball_mem_nhds (0 : A) hr))
  obtain ⟨v, hv', hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ_[p] (L '' V)
  choose a ha heq using (fun i => show ∃ g ∈ V, L g = v i from hv' i)
  let S := Finset.univ.image a
  let H := (Subgroup.closure (S : Set G)).topologicalClosure
  have hc : IsCompact (H : Set G) :=
    (Subgroup.isClosed_topologicalClosure _).isCompact
  have hm : Submodule.span ℚ_[p] (L '' V) ≤ curveSpace ℚ_[p] ρ H := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← heq i]
    have hi : a i ∈ H := (Subgroup.le_topologicalClosure _)
      (Subgroup.subset_closure (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    apply exp_tangent hr ρ he H
    apply padic_exp_powers (ha i).2 _ (hc.image he.continuous).isClosed
    intro n
    exact ⟨a i ^ n, H.pow_mem hi n, by simp [(ha i).1]⟩
  refine ⟨S, H.isOpen_of_mem_nhds (g := 1) ?_⟩
  filter_upwards [hv, matrix_chart hr ρ he H hc] with g hg hh
  exact hh.mpr (hm (Submodule.subset_span ⟨g,hg,rfl⟩))

end Q473Plus.Cad
