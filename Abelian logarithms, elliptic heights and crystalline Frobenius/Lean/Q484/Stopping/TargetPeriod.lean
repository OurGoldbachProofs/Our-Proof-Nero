import Q484.Readout.ShiftBasis

namespace Q484.Stopping
open Q484.Readout Matrix

theorem target_period {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (w : Fin d) (j : Option (Fin n)) (z : Fin n → ℂ) :
    shiftBasisForm h period t w j z =
      ∑ l, (shiftBaseFreq h w j l : ℂ) *
        (scaledPeriod period t (2 * Real.pi * Complex.I) *ᵥ z) l := by
  obtain ⟨u, rfl⟩ := t.surjective z
  have he : (period.trans t).symm (t u) = period.symm u := by
    change period.symm (t.symm (t u)) = period.symm u
    rw [t.symm_apply_apply]
  rw [scaledPeriod_marked]
  simp only [shiftBasisForm, periodForm, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearMap.proj_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Q484.Stopping
