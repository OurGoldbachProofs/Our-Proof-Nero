import Q484.Stopping.Distance

namespace Q484.JointCrystal
open Q484.Stopping

noncomputable def sectionCost (d b : ℕ) : ℝ :=
  (d : ℝ) * ((d.factorial : ℝ) * (((2^b : ℕ) : ℝ) + 1)^d)

theorem rowSection {I : Type} [Fintype I] {n b : ℕ}
    (f : Fin n → I → ℤ) (hli : LinearIndependent ℂ (fun i => integralForm ℂ (f i)))
    (hb : ∀ i a, (f i a).natAbs ≤ 2^b) :
    ∃ R : (Fin n → ℂ) →ₗ[ℂ] (I → ℂ), (∀ x, rowMap f (R x) = x) ∧
      ∀ x, ‖R x‖ ≤ sectionCost (Fintype.card I) b * ‖x‖ := by
  classical
  obtain ⟨e,heq⟩ := integralForm_column_basis f hli
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i a => f i (e a)
  have hne : A.det ≠ 0 := by
    intro hz
    apply heq
    change (A.map (Int.castRingHom ℂ)).det = 0
    have hdet : (Int.castRingHom ℂ) A.det = (A.map (Int.castRingHom ℂ)).det :=
      (Int.castRingHom ℂ).map_det A
    rw [← hdet, hz, map_zero]
  obtain ⟨hd,ha⟩ := pivot_cofactor_bounds A (2^b) hne (fun i a => hb i (e a))
  let M := A.map (Int.castRingHom ℂ)
  let L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x => M.det⁻¹ • M.adjugate.mulVec x
      map_add' := by intros; rw [Matrix.mulVec_add, smul_add]
      map_smul' := by
        intro c x
        rw [Matrix.mulVec_smul, smul_comm]
        rfl }
  refine ⟨(insertPivot e).comp L, ?_, ?_⟩
  · intro x
    have hM : M.det ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hd)
    change rowMap f (insertPivot e (L x)) = x
    rw [insertPivot_matrix f e]
    change M.mulVec (M.det⁻¹ • M.adjugate.mulVec x) = x
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, inv_smul_smul₀ hM]
  · intro x
    refine (insertPivot_norm e (L x)).trans ?_
    change ‖M.det⁻¹ • M.adjugate.mulVec x‖ ≤ _
    rw [norm_smul, norm_inv]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd)).trans ?_
    let C := (n.factorial : ℝ) * (((2^b : ℕ) : ℝ) + 1)^n
    have hc : 0 ≤ C := by unfold C; positivity
    have hnorm : ‖M.adjugate.mulVec x‖ ≤ (n : ℝ) * (C * ‖x‖) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      change ‖∑ j, M.adjugate i j * x j‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      have hh : ∀ j, ‖M.adjugate i j * x j‖ ≤ C * ‖x‖ := by
        intro j
        rw [norm_mul]
        exact mul_le_mul (ha i j) (norm_le_pi_norm x j) (norm_nonneg _) hc
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j))
    refine hnorm.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hn : n ≤ Fintype.card I := by simpa using Fintype.card_le_of_embedding e
    unfold sectionCost C
    exact mul_le_mul (Nat.cast_le.mpr hn)
      (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hn))
        (pow_le_pow_right₀ (by simp) hn) (by positivity) (by positivity))
      (by positivity) (by positivity)

end Q484.JointCrystal
