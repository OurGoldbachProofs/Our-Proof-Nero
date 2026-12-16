import Q484.Signed.CMMarkJetError
import Q484.Signed.CMMarkInverseDiagonal
import Q484.Signed.CMMarkJetInvBound

namespace Q484.Signed
open scoped Classical

variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {A B R : ℝ} {c : K} {d : ℕ}

theorem cm_mark_shift_inverse (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → K)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hR : R * A ≤ 1) (hc : c ≠ 0)
    (hsmall : ‖c‖ ≤ R * (1/2))
    (ha : CMJetBound (fun r : ↥S => ∑ j, r.val j) A B (cmJetMatrix S a)) :
    let M := cmJetMatrix S a - c⁻¹ • (1 : Matrix (↥S) (↥S) K)
    CMJetBound (fun r : ↥S => ∑ j, r.val j) 1 (A*B) M⁻¹ ∧ IsUnit M.det := by
  intro M
  let rank := fun r : ↥S => ∑ j, r.val j
  have diag (r : ↥S) : M r r ≠ 0 ∧ ‖(M r r)⁻¹‖ ≤ 1 := by
    have hz : ‖cmJetMatrix S a r r‖ ≤ A := by simpa using ha.bound r r
    simpa only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] using cm_mark_inverse_diagonal hA hR hc hsmall hz
  have zero (r s : ↥S) (hrs : rank r ≤ rank s) (hne : r ≠ s) : M r s = 0 := by
    suffices h : ¬ s.val ≤ r.val by
      simp only [M, Matrix.sub_apply, cmJetMatrix, Matrix.of_apply, ite_eq_right h,
        Matrix.smul_apply, Matrix.one_apply, ite_eq_right hne, smul_zero, sub_zero]
    intro h
    apply not_lt_of_ge hrs
    apply Finset.sum_lt_sum (fun i _ => h i)
    by_contra hn
    apply hne
    apply Subtype.ext
    funext i
    exact le_antisymm (le_of_not_gt fun e => hn ⟨i,Finset.mem_univ i,e⟩) (h i)
  refine cm_mark_jet_inv_bound rank M (by positivity) ?_ zero (fun r => (diag r).2)
    (fun r => (diag r).1)
  intro r s hne
  by_cases h : rank r ≤ rank s
  · rw [zero _ _ h hne, norm_zero]
    positivity
  have hp : 1 ≤ rank r - rank s := by omega
  have hpow : A ≤ A^(rank r - rank s) := by
    simpa only [pow_one] using pow_le_pow_right₀ hA hp
  have eq : M r s = cmJetMatrix S a r s := by simp [M,hne]
  rw [eq, mul_pow]
  exact (ha.bound r s).trans (mul_le_mul_of_nonneg_right hpow (by positivity))

end Q484.Signed
