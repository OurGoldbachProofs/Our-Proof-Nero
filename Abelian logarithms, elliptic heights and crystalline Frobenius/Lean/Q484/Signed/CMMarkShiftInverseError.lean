import Q484.Signed.CMMarkShiftInverse
import Q484.Signed.CMMarkJetInvDiff

namespace Q484.Signed
open scoped Classical

variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {A B R δ : ℝ} {c : K} {d : ℕ}

theorem cm_mark_shift_inverse_error (S : Finset (Fin d → ℕ)) (a b : (Fin d → ℕ) → K)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hR : R * A ≤ 1) (hc : c ≠ 0)
    (hsmall : ‖c‖ ≤ R * (1/2)) (hδ : 0 ≤ δ)
    (ha : CMJetError (fun r : ↥S => ∑ j, r.val j) A B δ (cmJetMatrix S a) (cmJetMatrix S b)) :
    let Z := c⁻¹ • (1 : Matrix (↥S) (↥S) K)
    CMJetError (fun r : ↥S => ∑ j, r.val j) A (A*B) δ
      (cmJetMatrix S a - Z)⁻¹ (cmJetMatrix S b - Z)⁻¹ := by
  intro Z
  obtain ⟨hM,hm⟩ := cm_mark_shift_inverse S a hA hB hR hc hsmall ha.left
  obtain ⟨hD,hd⟩ := cm_mark_shift_inverse S b hA hB hR hc hsmall ha.right
  refine cm_mark_jet_inv_error hm hd hM hD ?_ hA (by positivity) hδ
  rw [sub_sub_sub_cancel_right]
  refine ⟨ha.diff.zero, fun i j => (ha.diff.bound i j).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hB (le_mul_of_one_le_left hB hA) _) (by positivity)

end Q484.Signed
