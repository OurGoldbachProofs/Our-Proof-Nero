import Q484.Crystal.DefectGalois

noncomputable section
namespace Q484.Crystal
open UniformSpace
variable {p : ℕ} [Fact p.Prime]

theorem cpGalois_continuous (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    Continuous (cpGalois σ) := by
  change Continuous (Completion.map (fun x : PadicAlgCl p => σ x))
  exact Completion.continuous_map

theorem cpGalois_fix_padic (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : ℚ_[p]) :
    cpGalois σ (algebraMap ℚ_[p] ℂ_[p] x) = algebraMap ℚ_[p] ℂ_[p] x := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  change cpGalois σ ((algebraMap ℚ_[p] (PadicAlgCl p) x : PadicAlgCl p) : ℂ_[p]) = _
  rw [cpGalois_coe, σ.commutes]
  rfl

def cpGaloisHom (p : ℕ) [Fact p.Prime] :
    (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* (ℂ_[p] ≃ₐ[ℚ] ℂ_[p]) where
  toFun := cpGalois
  map_one' := by
    ext x
    change cpGalois (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) x = x
    refine Completion.induction_on x (p := fun z : ℂ_[p] =>
      cpGalois (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) z = z)
      (isClosed_eq (cpGalois_continuous _) continuous_id) ?_
    intro a
    exact cpGalois_coe 1 a
  map_mul' σ τ := by
    ext x
    change cpGalois (σ * τ) x = cpGalois σ (cpGalois τ x)
    refine Completion.induction_on x (p := fun z : ℂ_[p] =>
      cpGalois (σ * τ) z = cpGalois σ (cpGalois τ z))
      (isClosed_eq (cpGalois_continuous _) ((cpGalois_continuous σ).comp
        (cpGalois_continuous τ))) ?_
    intro a
    rw [cpGalois_coe, cpGalois_coe, cpGalois_coe]
    rfl

end Q484.Crystal
