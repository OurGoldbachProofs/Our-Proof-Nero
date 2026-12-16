import Q484.Crystal.DefectLocalGalois
import Q484.Crystal.DefectGaloisAction

namespace Q484.Crystal
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

variable {p : ℕ} [Fact p.Prime] {α ι : Type}
    [MulAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) α] [DecidableEq α]
    (M : α → ι → Matrix (Fin 2) (Fin 2) ℂ_[p])

theorem local_galois_period_mem_iff
    (act : endoTransport (cpGalois (p := p)) M)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (s : Finset α) (z : ℂ_[p]) :
    cpGalois g z ∈ periodField (algebraicClosure ℚ ℂ_[p]) (endoEntries M)
      (s.image (fun x => g • x)) ↔
    z ∈ periodField (algebraicClosure ℚ ℂ_[p]) (endoEntries M) s := by
  have ht := period_field_transport _ M (frobenius_covariant _ M act)
  refine ⟨fun hz => ?_, ht g s z⟩
  have h := ht g⁻¹ _ _ hz
  have hi : cpGalois g⁻¹ (cpGalois g z) = z := by
    change cpGaloisHom p g⁻¹ (cpGaloisHom p g z) = z
    rw [map_inv]
    exact (cpGaloisHom p g).symm_apply_apply z
  have he : (s.image (fun x => g • x)).image (fun x => g⁻¹ • x) = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      rwa [inv_smul_smul]
    · intro hx
      exact Finset.mem_image.mpr ⟨g • x, Finset.mem_image.mpr ⟨x,hx,rfl⟩, inv_smul_smul g x⟩
  rw [he, hi] at h
  exact h

end Q484.Crystal


