import Q484.Readout.JetOrbit
import Q484.Main.Orbit
import Q484.Criterion.Adjugate

namespace Q484.Readout
open Matrix Q484.Main Q484.Criterion
noncomputable section

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

def jetDirection (ι K : Type) [DecidableEq ι] [Field K] : Letter ι → K :=
  blockColumns ((1 : K), (0 : ι → K), fun j i : ι => (1 : Matrix ι ι K) i j)

theorem jetDirection_image (τ : K) (U : Matrix ι ι K) (z : ι → K) :
    periodDiagonal τ U *ᵥ (jetMatrix z *ᵥ jetDirection ι K) = periodVector τ U z := by
  unfold jetMatrix jetDirection
  rw [LinearMap.toMatrix'_mulVec]
  change periodDiagonal τ U *ᵥ (coordinateShear (-z) (blockColumns _)) = _
  rw [← blockColumns_jetShear]
  change periodDiagonal τ U *ᵥ blockColumns ((1 : K), (0 : ι → K) - (1 : K) • z,
    fun j i : ι => (1 : Matrix ι ι K) i j) = _
  rw [periodDiagonal_apply, mul_one, one_smul, zero_sub, Matrix.mulVec_neg]
  funext s
  rcases s with (_ | i | ij)
  · rfl
  · rfl
  · change (U * (1 : Matrix ι ι K)) ij.1 ij.2 = U ij.1 ij.2
    rw [Matrix.mul_one]

theorem jet_sample_transport (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (z a : ι → ℂ)
    (fz fa : ℂ) :
    tensorAction k (periodDiagonal τ U * jetMatrix z)
      (polyH k (pureCoordinates k) (jetMatrix z) (jetMatrix a)
        (jetDirection ι ℂ) fz fa) =
      sample k τ U z - (fz / fa) • sample k τ U a := by
  have h := polyH_transformed k (pureCoordinates k) (periodDiagonal τ U)
    (jetMatrix z) (jetMatrix a) (jetDirection ι ℂ) fz fa
    (tensorAction k (periodDiagonal τ U * jetMatrix z)).toLinearMap
    (pureCoordinates_smul k) (tensorAction_mul_pure k _ _)
  rw [jetMatrix_det, one_pow, one_smul, jetDirection_image, jetDirection_image] at h
  exact h

theorem jet_sample_normalized (k : ℕ) (τ : ℂ)
    (Ω : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (U : Matrix ι ι ℂ)
    (hU : ∀ x, U *ᵥ x = τ • Ω.symm x) (z a : ι → ℂ) (fz fa : ℂ) :
    tensorAction k (τ • jetIncrementMatrix Ω z)
      (polyH k (pureCoordinates k) (jetMatrix z) (jetMatrix a)
        (jetDirection ι ℂ) fz fa) =
      sample k τ U z - (fz / fa) • sample k τ U a := by
  rw [jetOrbit_of_matrix τ Ω z U hU]
  exact jet_sample_transport k τ U z a fz fa

end
end Q484.Readout
