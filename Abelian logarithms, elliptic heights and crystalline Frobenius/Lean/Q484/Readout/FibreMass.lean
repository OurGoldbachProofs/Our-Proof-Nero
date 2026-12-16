import Q484.Readout.FibreLinear

namespace Q484.Readout
open Matrix

theorem fibreLinear_mass {I V J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (e : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ))
    (u : (Fin d → ℂ) →ₗ[ℂ] (I → ℂ))
    (H : J → (I → ℂ) →ₗ[ℂ] ℂ) (m : J → I → ℤ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    {R : ℝ} (hm : ∀ j i, ‖(m j i : ℂ)‖ ≤ R) :
    let T := (e.trans t).toLinearMap.comp u
    (∑ j, ∑ k, ‖(H j).comp T (Pi.single k 1)‖) ≤
      (∑ _j : J, ∑ k, ‖(2 * Real.pi * Complex.I : ℂ)‖ * ∑ i, ‖u (Pi.single k 1) i‖) * R := by
  intro T
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  change ‖H j (t (e (u (Pi.single k 1))))‖ ≤ _
  rw [← periodMatrix_apply, hp, norm_mul, mul_assoc _ _ R]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hm j i) (norm_nonneg _)

end Q484.Readout

