import Q484.FourierCut.NodeInverse
import Q484.FourierCut.NodeInverseBound
import Q484.FourierCut.NodeSymbolBound

namespace Q484.FourierCut
open Q484.Readout Filter
set_option maxHeartbeats 1200000

theorem node_matrix_bounds {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (a : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ᶠ m : ℕ in atTop, ∀ z : Fin n → ℂ, ‖z‖ ≤ (m:ℝ)^a →
      let M := shiftBasisMatrix (flattenShift n) period t (t.symm z)
      M⁻¹ * M = 1 ∧ (∀ i j, ‖M i j‖ ≤ (m:ℝ)^e) ∧
      (∀ i j, ‖M⁻¹ i j‖ ≤ (m:ℝ)^e) ∧
      (∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ (m:ℝ)^e) := by
  let A := shiftBasisMatrix (flattenShift n) period t 0
  obtain ⟨b,hb,hv⟩ := node_direction_bound period t a
  obtain ⟨e,he,hl⟩ := node_inverse_bound A⁻¹ b
  refine ⟨e,hb.trans_le he,?_⟩
  filter_upwards [hv,hl,eventually_ge_atTop 1] with m hdir hinv hm
  intro z hz M
  have hle : (m:ℝ)^b ≤ (m:ℝ)^e := pow_le_pow_right₀ (by exact_mod_cast hm) he
  have hM := node_symbol_bound M (hdir z hz)
  refine ⟨Matrix.nonsing_inv_mul _ (shiftBasisMatrix_unit _ _ _ _),
    fun i j => (hM i j).trans hle, ?_, fun i => (hdir z hz i).trans hle⟩
  have hA : A⁻¹⁻¹ = A :=
    Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv A (shiftBasisMatrix_unit _ _ _ _))
  have h := hinv M hM
  rw [hA] at h
  rw [show M⁻¹ = A⁻¹ - A⁻¹ * (M - A) * A⁻¹ from
    node_inverse (flattenShift n) period t (t.symm z)]
  exact h

end Q484.FourierCut
