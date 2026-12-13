import Mathlib

namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem square_split (U : H ≃ₗᵢ[ℂ] H) (x : H) (hx : U (U x) = x) :
    ∃ y z : H, U y = y ∧ U z = -z ∧ x = y + z ∧ ‖y‖ ≤ ‖x‖ ∧ ‖z‖ ≤ ‖x‖ := by
  refine ⟨(2:ℂ)⁻¹ • (x + U x), (2:ℂ)⁻¹ • (x - U x), ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, map_add, hx, add_comm (U x)]
  · rw [map_smul, map_sub, hx, ← smul_neg, neg_sub]
  · rw [← smul_add, show (x + U x) + (x - U x) = (2:ℂ) • x by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · rw [norm_smul, norm_inv, Complex.norm_ofNat]
    have h := norm_add_le x (U x)
    rw [U.norm_map] at h
    linarith
  · rw [norm_smul, norm_inv, Complex.norm_ofNat]
    have h := norm_sub_le x (U x)
    rw [U.norm_map] at h
    linarith

#print axioms square_split
end Sym.Average
