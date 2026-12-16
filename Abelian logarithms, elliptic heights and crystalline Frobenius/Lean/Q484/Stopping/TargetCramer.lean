import Q484.Crystal.Minor

namespace Q484.Stopping

theorem target_cramer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det ≠ 0)
    (u : Fin n → ℂ) {H : ℝ} (hH : 1 ≤ H)
    (hb : ∀ i j, ‖(A i j : ℂ)‖ ≤ H)
    (hu : ∀ i, ‖∑ j, (A i j : ℂ) * u j‖ ≤ H) (j : Fin n) :
    ‖u j‖ ≤ (n.factorial : ℝ) * H^n := by
  let M := A.map (Int.castRingHom ℂ)
  have hd : 1 ≤ ‖M.det‖ := by
    have e : (Int.castRingHom ℂ) A.det = M.det := (Int.castRingHom ℂ).map_det A
    rw [← e]
    change 1 ≤ ‖(A.det : ℂ)‖
    rw [Complex.norm_intCast]
    have hz : (1 : ℤ) ≤ |A.det| := by
      have := abs_pos.mpr h
      omega
    exact_mod_cast hz
  have hc : M.cramer (M.mulVec u) = M.det • u := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hj := congrFun hc j
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hj
  calc
    _ ≤ ‖M.det * u j‖ := by
      rw [norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hd
    _ = ‖(M.updateCol j (M.mulVec u)).det‖ := by rw [hj]
    _ ≤ _ := by
      apply Q484.Crystal.complex_minor_size
      intro i l
      by_cases he : l = j
      · subst l
        have hi : ‖M.mulVec u i‖ ≤ H := hu i
        simpa using hi
      · rw [Matrix.updateCol_ne he]
        exact hb i l

end Q484.Stopping
