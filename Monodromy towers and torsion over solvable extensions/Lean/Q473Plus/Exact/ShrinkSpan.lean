import Q473Plus.Cad.MatrixLog

namespace Q473Plus.Exact
open Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {V A : Type*}
    [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A] [IsUltrametricDist A]
    [AddCommGroup V] [Module ℤ_[p] V] [TopologicalSpace V]

theorem shrinkSpan (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ι : V →ₗ[ℤ_[p]] A) (emb : IsEmbedding ι)
    (H : ℕ → Subgroup Aˣ)
    (shrink : ∀ W ∈ 𝓝 (1 : Aˣ), ∀ᶠ n in atTop, (H n : Set Aˣ) ⊆ W)
    (L : ℕ → Submodule ℤ_[p] V)
    (span : ∀ n, Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) ''
      (H n : Set Aˣ)) = (L n).map ι) :
    ∀ W ∈ 𝓝 (0 : V), ∀ᶠ n in atTop, (L n : Set V) ⊆ W := by
  intro W hw
  rw [emb.nhds_eq_comap,map_zero] at hw
  obtain ⟨U,hu,sub⟩ := Filter.mem_comap.mp hw
  obtain ⟨r,pos,ball⟩ := Metric.mem_nhds_iff.mp hu
  have t : Tendsto (fun g : Aˣ => matrixLog hr g.val) (𝓝 1) (𝓝 0) :=
    (matrixLog_tendsto hr).comp (Units.continuous_val.tendsto 1)
  filter_upwards [shrink _ (t (Metric.ball_mem_nhds _ pos))] with n hn
  intro x hx
  apply sub
  change ι x ∈ U
  apply ball
  have h : ι x ∈ Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) ''
      (H n : Set Aˣ)) := by rw [span]; exact ⟨x,hx,rfl⟩
  simp only [Metric.mem_ball,dist_zero_right]
  generalize ι x = y at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,hg,rfl⟩ := hy
    have hh : matrixLog hr g.val ∈ Metric.ball (0 : A) r := hn hg
    simpa only [Metric.mem_ball,dist_zero_right] using hh
  | zero => simpa using pos
  | add a b _ _ ha hb => exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)
  | smul c a _ ha =>
    rw [← IsScalarTower.algebraMap_smul ℚ_[p] c a,norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.property) ha

end Q473Plus.Exact
