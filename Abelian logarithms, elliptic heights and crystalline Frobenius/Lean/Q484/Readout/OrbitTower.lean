import Q484.Readout.LevelEmbedding
import Q484.Readout.ConjugateTower

namespace Q484.Readout
open Q484.Quant
noncomputable section

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω]

theorem lift_tower (σ : K →ₐ[ℚ] ℂ) (τ : Ω →ₐ[ℚ] ℂ)
    (hτ : ∀ x : K, τ (algebraMap K Ω x) = σ x) :
    letI := σ.toRingHom.toAlgebra
    letI := τ.toRingHom.toAlgebra
    IsScalarTower K Ω ℂ := by
  letI := σ.toRingHom.toAlgebra
  letI := τ.toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun x => (hτ x).symm

variable [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

def towerEmbedding (L : IntermediateField K Ω) : L →ₐ[ℚ] ℂ :=
  levelEmbedding (IsScalarTower.toAlgHom ℚ Ω ℂ) L

theorem towerEmbedding_base (L : IntermediateField K Ω) (x : K) :
    towerEmbedding L (algebraMap K L x) = algebraMap K ℂ x :=
  (IsScalarTower.algebraMap_apply K Ω ℂ x).symm

theorem towerEmbedding_orbit (L : IntermediateField K Ω) [NumberField L]
    (g : L ≃ₐ[K] L) :
    orbitEmbedding (towerEmbedding L) g =
      (conjugateEmbedding K L Ω g).restrictScalars ℚ := by
  ext x
  rfl

theorem towerEmbedding_imaginary (hi : ∃ i : K, i^2 = -1) :
    ∃ i : K, i^2 = -1 ∧ algebraMap K ℂ i = Complex.I ∧
      ∀ L : IntermediateField K Ω, towerEmbedding L (algebraMap K L i) = Complex.I := by
  obtain ⟨i, h, hs⟩ := choose_imaginary (IsScalarTower.toAlgHom ℚ K ℂ) hi
  exact ⟨i, h, hs, fun L => (towerEmbedding_base L i).trans hs⟩

end
end Q484.Readout
