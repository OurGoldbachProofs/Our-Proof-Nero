import Q484.Curve.LocalDegree
import Q484.Curve.CompletionAlgebra

namespace Q484.Curve
noncomputable section

private theorem uniformLinear {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℚ_[2] E] [Module ℚ_[2] F]
    [UniformSpace E] [UniformSpace F] [IsUniformAddGroup E] [IsUniformAddGroup F]
    [T2Space E] [ContinuousSMul ℚ_[2] E] [ContinuousSMul ℚ_[2] F]
    [FiniteDimensional ℚ_[2] E] (f : E →ₗ[ℚ_[2]] F) :
    UniformContinuous f :=
  uniformContinuous_addMonoidHom_of_continuous f.continuous_of_finiteDimensional

private theorem uniformUnique (E : Type) [AddCommGroup E] [Module ℚ_[2] E]
    [FiniteDimensional ℚ_[2] E] (u v : UniformSpace E)
    [@IsUniformAddGroup E u _] [@IsUniformAddGroup E v _]
    [@T2Space E u.toTopologicalSpace] [@T2Space E v.toTopologicalSpace]
    [@ContinuousSMul ℚ_[2] E _ _ u.toTopologicalSpace]
    [@ContinuousSMul ℚ_[2] E _ _ v.toTopologicalSpace] : u = v := by
  apply le_antisymm
  · exact le_iff_uniformContinuous_id.mpr
      (@uniformLinear E E _ _ _ _ u v _ _ _ _ _ _ LinearMap.id)
  · exact le_iff_uniformContinuous_id.mpr
      (@uniformLinear E E _ _ _ _ v u _ _ _ _ _ _ LinearMap.id)

private instance completionFinite : FiniteDimensional ℚ_[2] DescentCompletion :=
  FiniteDimensional.of_finrank_pos (by rw [descentLocalDegree]; decide)

section
variable (L : Type) [Field L] [Algebra ℚ_[2] L] [FiniteDimensional ℚ_[2] L]
  [UniformSpace L] [IsUniformAddGroup L] [T2Space L] [ContinuousSMul ℚ_[2] L]

private theorem spectralUniform :
    (inferInstance : UniformSpace L) =
      (spectralNorm.nontriviallyNormedField ℚ_[2] L).toUniformSpace := by
  let _ := spectralNorm.nontriviallyNormedField ℚ_[2] L
  let _ := spectralNorm.normedAlgebra ℚ_[2] L
  apply uniformUnique

@[instance_reducible] private def normalizedField : NontriviallyNormedField L :=
  { spectralNorm.nontriviallyNormedField ℚ_[2] L with
    toMetricSpace := (spectralNorm.nontriviallyNormedField ℚ_[2] L).toMetricSpace.replaceUniformity
      (congrArg (fun u : UniformSpace L => @uniformity L u) (spectralUniform L)) }
end

instance descentCompletionNontriviallyNormedField :
    NontriviallyNormedField DescentCompletion :=
  normalizedField DescentCompletion

instance descentCompletionNormedField : NormedField DescentCompletion :=
  descentCompletionNontriviallyNormedField.toNormedField

instance descentCompletionNormedAlgebra : NormedAlgebra ℚ_[2] DescentCompletion where
  __ := descentCompletionAlgebra
  norm_smul_le := (spectralNorm.normedAlgebra ℚ_[2] DescentCompletion).norm_smul_le

instance descentCompletionProper : ProperSpace DescentCompletion :=
  @FiniteDimensional.proper ℚ_[2] _ DescentCompletion _ _ _ completionFinite

instance descentCompletionUltra : IsUltrametricDist DescentCompletion :=
  IsUltrametricDist.of_normedAlgebra ℚ_[2]

end
end Q484.Curve
