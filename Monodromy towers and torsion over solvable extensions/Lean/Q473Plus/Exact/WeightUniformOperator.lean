import Mathlib

namespace Q473Plus.Exact.Words
open Matrix

abbrev WeightEnd (p n : ℕ) [Fact p.Prime] :=
  (Fin n → ℚ_[p]) →L[ℚ_[p]] (Fin n → ℚ_[p])

noncomputable def weightOperator (p n : ℕ) [Fact p.Prime] :
    Matrix (Fin n) (Fin n) ℤ_[p] →+* WeightEnd p n where
  toFun M := (Matrix.toLin' ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix M)).toContinuousLinearMap
  map_add' M N := by
    apply ContinuousLinearMap.ext
    intro X
    change ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (M+N)) *ᵥ X = _
    rw [map_add,add_mulVec]
    rfl
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro X
    change ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (0 : Matrix (Fin n) (Fin n) ℤ_[p])) *ᵥ X = 0
    rw [map_zero,zero_mulVec]
  map_mul' M N := by
    apply ContinuousLinearMap.ext
    intro X
    change ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (M*N)) *ᵥ X = _
    rw [map_mul,← mulVec_mulVec]
    rfl
  map_one' := by
    apply ContinuousLinearMap.ext
    intro X
    change ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (1 : Matrix (Fin n) (Fin n) ℤ_[p])) *ᵥ X = X
    rw [map_one,one_mulVec]

theorem weightOperator_injective (p n : ℕ) [Fact p.Prime] :
    Function.Injective (weightOperator p n) := by
  intro M N h
  have eq : (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M = (algebraMap ℤ_[p] ℚ_[p]).mapMatrix N := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro X
    exact congrArg (fun u : WeightEnd p n => u X) h
  apply Matrix.ext
  intro i j
  exact Subtype.ext (congrArg (fun u : Matrix (Fin n) (Fin n) ℚ_[p] => u i j) eq)

theorem weightOperator_continuous (p n : ℕ) [Fact p.Prime] :
    Continuous (weightOperator p n) := by
  let T : Matrix (Fin n) (Fin n) ℚ_[p] →ₗ[ℚ_[p]] WeightEnd p n :=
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
  have h : Continuous (fun M : Matrix (Fin n) (Fin n) ℤ_[p] =>
      (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M) := by
    apply continuous_matrix
    intro i j
    exact continuous_subtype_val.comp (continuous_id.matrix_elem i j)
  exact T.continuous_of_finiteDimensional.comp h

end Q473Plus.Exact.Words
