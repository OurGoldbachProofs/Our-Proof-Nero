import Q473Plus.Surface.DualRange

namespace Q473Plus.Surface
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem rationalOperator_continuous (p : ℕ) [Fact p.Prime] :
    Continuous (rationalOperator p) := by
  let T : Matrix (Fin 4) (Fin 4) ℚ_[p] →ₗ[ℚ_[p]] SurfaceEnd p :=
    { toFun := fun M => (Matrix.toLin' M).toContinuousLinearMap
      map_add' := by
        intro M N
        apply ContinuousLinearMap.ext
        intro X
        exact add_mulVec M N X
      map_smul' := by
        intro s M
        apply ContinuousLinearMap.ext
        intro X
        exact smul_mulVec s M X }
  have h : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℤ_[p] =>
      (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M) := by
    apply continuous_matrix
    intro i j
    exact continuous_subtype_val.comp (continuous_id.matrix_elem i j)
  exact T.continuous_of_finiteDimensional.comp h

theorem dualFrame_continuous (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (F : (SurfaceEnd p)ˣ) : Continuous (dualFrame G F) := by
  have hc : Continuous (fun x : G => (dualFrame G F x).val) := by
    change Continuous (fun x : G =>
      F.val * rationalOperator p (x.val⁻¹).valᵀ * (F⁻¹).val)
    have hi : Continuous (fun x : G => (x.val⁻¹).valᵀ) :=
      (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_transpose
    exact (continuous_const.mul ((rationalOperator_continuous p).comp hi)).mul continuous_const
  apply Units.continuous_iff.mpr
  refine ⟨hc,?_⟩
  simpa only [Function.comp_def,map_inv] using hc.comp (continuous_inv : Continuous (Inv.inv : G → G))

end Q473Plus.Surface
