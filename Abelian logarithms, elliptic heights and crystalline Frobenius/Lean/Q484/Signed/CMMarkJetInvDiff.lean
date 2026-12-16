import Q484.Signed.CMMarkJetError

namespace Q484.Signed

variable {K X : Type} [NormedField K] [IsUltrametricDist K] [Fintype X] [DecidableEq X]
    {rank : X → ℕ} {A B δ : ℝ} {M D : Matrix X X K}

theorem cm_mark_jet_inv_diff (hm : IsUnit M.det) (hd : IsUnit D.det)
    (hM : CMJetBound rank 1 B M⁻¹) (hD : CMJetBound rank 1 B D⁻¹)
    (he : CMJetBound rank (A*δ) B (M-D)) (ha : 0 ≤ A) (hb : 0 ≤ B) (hδ : 0 ≤ δ) :
    CMJetBound rank (A*δ) B (M⁻¹-D⁻¹) := by
  have rev : CMJetBound rank (A*δ) B (D-M) := by
    rw [← neg_sub M D]
    constructor
    · intro i j hij
      rw [Matrix.neg_apply, he.zero i j hij, neg_zero]
    · intro i j
      rw [Matrix.neg_apply, norm_neg]
      exact he.bound i j
  have eq : M⁻¹ * (D-M) * D⁻¹ = M⁻¹-D⁻¹ := by
    rw [mul_sub, sub_mul, Matrix.mul_assoc, D.mul_nonsing_inv hd, M.nonsing_inv_mul hm,
      Matrix.mul_one, Matrix.one_mul]
  have h := (hM.mul rev zero_le_one (mul_nonneg ha hδ) hb).mul hD
    (by positivity) zero_le_one hb
  rwa [eq, one_mul, mul_one] at h

theorem cm_mark_jet_inv_error (hm : IsUnit M.det) (hd : IsUnit D.det)
    (hM : CMJetBound rank 1 B M⁻¹) (hD : CMJetBound rank 1 B D⁻¹)
    (he : CMJetBound rank (A*δ) B (M-D)) (ha : 1 ≤ A) (hb : 0 ≤ B) (hδ : 0 ≤ δ) :
    CMJetError rank A B δ M⁻¹ D⁻¹ := by
  have lift {T : Matrix X X K} (h : CMJetBound rank 1 B T) : CMJetBound rank A B T :=
    ⟨h.zero, fun i j => (h.bound i j).trans (mul_le_mul_of_nonneg_right ha (pow_nonneg hb _))⟩
  exact ⟨lift hM, lift hD, cm_mark_jet_inv_diff hm hd hM hD he (zero_le_one.trans ha) hb hδ⟩

end Q484.Signed
