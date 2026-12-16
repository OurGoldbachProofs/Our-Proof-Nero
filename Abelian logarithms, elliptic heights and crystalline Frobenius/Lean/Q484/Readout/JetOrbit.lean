import Q484.Readout.JetPeriod
import Q484.Readout.JetDet
import Q484.Local.Shear

namespace Q484.Readout
open Matrix

variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Matrix of the actual local label increment, in column coordinates. -/
noncomputable def jetIncrementMatrix (Ω : (ι → K) ≃ₗ[K] (ι → K)) (z : ι → K) :=
  LinearMap.toMatrix' ((blockColumns (ι := ι) (K := K)).symm.trans
    ((Q484.Local.jetIncrement Ω z).trans blockColumns)).toLinearMap

theorem jetOrbit_of_matrix (τ : K) (Ω : (ι → K) ≃ₗ[K] (ι → K))
    (z : ι → K) (U : Matrix ι ι K) (hU : ∀ x, U *ᵥ x = τ • Ω.symm x) :
    τ • jetIncrementMatrix Ω z = periodDiagonal τ U * jetMatrix z := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨⟨x, v, S⟩, he⟩ := (blockColumns (ι := ι) (K := K)).surjective
    (Pi.single i 1)
  rw [← he, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, jetMatrix,
    jetIncrementMatrix, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    ← blockColumns_jetShear, Q484.Local.jetIncrement_apply]
  change τ • blockColumns (x, Ω.symm (v - x • z), fun j => Ω.symm (S j)) =
    periodDiagonal τ U *ᵥ blockColumns (x, v - x • z, S)
  rw [periodDiagonal_apply, ← map_smul]
  simp only [hU]
  rfl

theorem jetOrbit (τ : K) (Ω : (ι → K) ≃ₗ[K] (ι → K)) (z : ι → K) :
    τ • jetIncrementMatrix Ω z =
      periodDiagonal τ (τ • LinearMap.toMatrix' Ω.symm.toLinearMap) * jetMatrix z := by
  apply jetOrbit_of_matrix
  intro x
  rw [Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

end Q484.Readout
