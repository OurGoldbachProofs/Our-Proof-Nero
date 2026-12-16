import Mathlib

noncomputable section
namespace Q484.Crystal
open UniformSpace.Completion
variable {p : ℕ} [Fact p.Prime]

theorem cp_fix_rat (σ : ℂ_[p] ≃+* ℂ_[p]) (r : ℚ) :
    σ (r : ℂ_[p]) = (r : ℂ_[p]) := map_ratCast σ r

def cpRatEquiv (σ : ℂ_[p] ≃+* ℂ_[p]) : ℂ_[p] ≃ₐ[ℚ] ℂ_[p] where
  toRingEquiv := σ
  commutes' r := cp_fix_rat σ r

theorem cpGalois_isometry (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    Isometry σ := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (spectralNorm_eq_of_equiv σ (x - y)).symm

def cpGalois (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : ℂ_[p] ≃ₐ[ℚ] ℂ_[p] :=
  cpRatEquiv (mapRingEquiv σ.toRingEquiv (cpGalois_isometry σ).continuous
    (cpGalois_isometry σ.symm).continuous)

theorem cpGalois_coe (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) :
    cpGalois σ (x : ℂ_[p]) = (σ x : ℂ_[p]) :=
  mapRingHom_coe (f := σ.toRingEquiv.toRingHom) (cpGalois_isometry σ).continuous x

end Q484.Crystal
