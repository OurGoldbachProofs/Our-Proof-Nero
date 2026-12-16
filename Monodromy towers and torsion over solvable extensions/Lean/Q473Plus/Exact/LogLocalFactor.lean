import Q473Plus.Exact.ExpLocalFactor
namespace Q473Plus.Exact
open NormedSpace Filter Topology Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [ProperSpace A] [IsUltrametricDist A]

theorem log_local_factor (hr : 0 < (expSeries ℚ_[p] A).radius) (U : Set A) (hu : U ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 (1 : A), ∃ y : Aˣ, y.val ∈ U ∧ (y⁻¹).val ∈ U ∧
      matrixLog hr g = (g - 1) * y.val := by
  let V := {y : Aˣ | y.val ∈ U ∧ (y⁻¹).val ∈ U}
  have hv : V ∈ 𝓝 (1 : Aˣ) := by
    have c : Tendsto (fun y : Aˣ => y.val) (𝓝 1) (𝓝 1) := Units.continuous_val.tendsto 1
    have d : Tendsto (fun y : Aˣ => (y⁻¹).val) (𝓝 1) (𝓝 1) := by
      have t : Continuous (fun y : Aˣ => (y⁻¹).val) := Units.continuous_val.comp continuous_inv
      simpa only [inv_one,Units.val_one] using t.tendsto 1
    exact (show ∀ᶠ y : Aˣ in 𝓝 1, y.val ∈ U from c hu).and (show ∀ᶠ y : Aˣ in 𝓝 1, (y⁻¹).val ∈ U from d hu)
  have h : Units.val '' V ∈ 𝓝 (1 : A) :=
    Units.isOpenMap_val.image_mem_nhds hv
  filter_upwards [log_factor_near hr _ h] with g hg
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hg
  refine ⟨y⁻¹,hy.2,by simpa using hy.1,?_⟩
  rw [he,mul_assoc,Units.mul_inv,mul_one]
end Q473Plus.Exact
