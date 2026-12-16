import Q484.FourierCut.NodeDirections
import Q484.FourierCut.NodeMatrixBounds
import Q484.Readout.JetOrbit

namespace Q484.ChartPhysical
open Q484.Readout Q484.Main Q484.FourierCut Q484.Smooth Filter
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))

local notation "τ₀" => (2 * (Real.pi : ℂ) * Complex.I)
local notation "D₀" => Fintype.card (Fin 1 × Letter (Fin n))

def sampleIndex (n : ℕ) : Letter (Fin n) ≃ Fin (Fintype.card (Fin 1 × Letter (Fin n))) :=
  (Equiv.uniqueProd (Letter (Fin n)) (Fin 1)).symm.trans
    (Fintype.equivFin (Fin 1 × Letter (Fin n)))

/-- The Fourier matrix has the frequency on its second axis. -/
theorem signedSample_entry (z : Fin n → ℂ) (i j : Letter (Fin n)) :
    shiftBasisMatrix (flattenShift n) e t (t.symm z) (sampleIndex n i) (sampleIndex n j) =
      τ₀ * jetIncrementMatrix (e.trans t) z j i := by
  let ξ : Fin D₀ → ℂ := Pi.single (sampleIndex n i) 1
  let v := ∑ r, ξ r • symbolDirections (shiftBasisMatrix (flattenShift n) e t (t.symm z)) r
  have hξ : (fun k => ξ (sampleIndex n k)) = Pi.single i (1 : ℂ) := by
    funext k
    simp [ξ, Pi.single_apply]
  have hv : v (sampleIndex n j) = jetIncrementMatrix (e.trans t) z j i := by
    rw [jetIncrementMatrix, LinearMap.toMatrix'_apply, ← hξ]
    rcases j with (_ | k | ⟨k,l⟩)
    · exact fourierDirection_mark e t (t.symm z) ξ
    · have h := nodeDirections_lift e t z ξ none
      rw [gridComplexLift_none, map_zero, smul_zero, zero_add, periodMatrix_apply,
        if_pos rfl] at h
      have h' := congrArg e.symm (congrArg t.symm h)
      simp only [LinearEquiv.symm_apply_apply] at h'
      exact congrFun h' k
    · have h := nodeDirections_lift e t z ξ (some l)
      rw [gridComplexLift_some, periodMatrix_apply, if_neg (by simp : some l ≠ none),
        sub_zero] at h
      have h' := congrArg e.symm (congrArg t.symm h)
      simp only [LinearEquiv.symm_apply_apply] at h'
      exact congrFun h' k
  rw [← hv]
  have ht : τ₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  simp [v, ξ, symbolDirections]
  field_simp

theorem signedSample (a : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ m : ℕ in atTop, ∀ z : Fin n → ℤ, (∀ i, (z i).natAbs ≤ m^a) →
      let y := fun i => (z i : ℂ)
      let M := shiftBasisMatrix (flattenShift n) e t (t.symm y)
      M⁻¹ * M = 1 ∧ (∀ i j, ‖M i j‖ ≤ (m:ℝ)^b) ∧
      (∀ i j, ‖M⁻¹ i j‖ ≤ (m:ℝ)^b) ∧
      (∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ (m:ℝ)^b) ∧
      M.submatrix (sampleIndex n) (sampleIndex n) =
        (periodDiagonal τ₀ (τ₀ • LinearMap.toMatrix' (e.trans t).symm.toLinearMap) *
          jetMatrix y).transpose := by
  obtain ⟨b,hb,hm⟩ := node_matrix_bounds e t a
  refine ⟨b,hb,?_⟩
  filter_upwards [hm] with m h
  intro z hz y M
  have hy : ‖y‖ ≤ (m:ℝ)^a := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)^a)).mpr
    intro i
    simp only [y, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hz i
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h y hy
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  rw [← jetOrbit]
  ext i j
  exact signedSample_entry e t y i j

end
end Q484.ChartPhysical
