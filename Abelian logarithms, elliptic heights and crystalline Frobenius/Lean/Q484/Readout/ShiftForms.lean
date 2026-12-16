import Q484.Readout.ShiftDirection

namespace Q484.Readout
open Matrix
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (mark : V) (m : Option (Fin n) → Fin n → ℤ) (a : ℤ)

def periodForm (j : Option (Fin n)) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  (2 * Real.pi * Complex.I) •
    ∑ k, (m j k : ℂ) • ((LinearMap.proj k).comp (period.trans t).symm.toLinearMap)

def periodDelta : ℂ :=
  periodForm period t m none (t mark) - 2 * Real.pi * Complex.I * a

theorem periodForm_per (j : Option (Fin n)) (y : Fin n → ℂ) :
    periodForm period t m j (periodMatrix period t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ k, (m j k : ℂ) * y k := by
  have he : periodMatrix period t *ᵥ y = (period.trans t) y := periodMatrix_apply period t y
  simp only [periodForm, he, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.proj_apply, smul_eq_mul]

theorem periodForm_mark :
    periodForm period t m none (t mark) =
      2 * Real.pi * Complex.I * a + periodDelta period t mark m a := by
  unfold periodDelta
  ring

end
end Q484.Readout
