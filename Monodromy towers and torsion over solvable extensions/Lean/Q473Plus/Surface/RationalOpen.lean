import Q473Plus.Surface.ChartOperator

namespace Q473Plus.Surface
open Filter Topology Matrix
variable {p : ℕ} [Fact p.Prime]

theorem rational_open (p : ℕ) [Fact p.Prime] :
    ∀ᶠ T in 𝓝 (0 : SurfaceEnd p), ∃ M, rationalOperator p M = T := by
  let L : SurfaceEnd p →ₗ[ℚ_[p]] Matrix (Fin 4) (Fin 4) ℚ_[p] :=
    { toFun := fun T => Matrix.toLin'.symm T.toLinearMap
      map_add' := fun T U => map_add Matrix.toLin'.symm T.toLinearMap U.toLinearMap
      map_smul' := fun s T => map_smul Matrix.toLin'.symm s T.toLinearMap }
  have h (i j : Fin 4) : ∀ᶠ T in 𝓝 (0 : SurfaceEnd p), ‖L T i j‖ ≤ 1 := by
    have c := (L.continuous_of_finiteDimensional.matrix_elem i j).norm
    have v : ‖L 0 i j‖ < 1 := by simp
    exact ((c.continuousAt.eventually (gt_mem_nhds v))).mono fun _ ht => le_of_lt ht
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with T ht
  let M : Matrix (Fin 4) (Fin 4) ℤ_[p] := Matrix.of fun i j => ⟨L T i j,ht i j⟩
  have e : (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M = Matrix.toLin'.symm T.toLinearMap := rfl
  refine ⟨M,?_⟩
  change (Matrix.toLin' ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix M)).toContinuousLinearMap = T
  rw [e,LinearEquiv.apply_symm_apply]
  rfl

theorem deep_rational_open (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ∀ᶠ T in 𝓝 (0 : SurfaceEnd p), ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]),
      rationalOperator p (Matrix.toLin'.symm ((p : ℤ_[p])^d • N)) = T := by
  let s := algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p])^d)
  have hs : s ≠ 0 := fun h => pow_ne_zero d (NeZero.ne (p : ℤ_[p])) (Subtype.ext h)
  have lim : Tendsto (fun T : SurfaceEnd p => s⁻¹ • T) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun T : SurfaceEnd p => s⁻¹ • T) := by fun_prop
    have z : s⁻¹ • (0 : SurfaceEnd p) = 0 := by
      apply ContinuousLinearMap.ext
      intro X
      exact smul_zero s⁻¹
    simpa only [z] using c.tendsto 0
  filter_upwards [lim.eventually (rational_open p)] with T ht
  obtain ⟨M,hM⟩ := ht
  refine ⟨Matrix.toLin' M,?_⟩
  rw [map_smul,LinearEquiv.symm_apply_apply,map_smul,hM,← IsScalarTower.algebraMap_smul ℚ_[p]]
  exact smul_inv_smul₀ hs T

end Q473Plus.Surface


