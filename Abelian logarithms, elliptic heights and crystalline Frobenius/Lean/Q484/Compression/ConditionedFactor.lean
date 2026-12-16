import Q484.Smooth.TensorWave

namespace Q484.Compression
open Q484.Smooth

variable {I F R : Type*} [Fintype I] [Fintype F] [DecidableEq F]
  [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

/-- Restrict the full conditioned system to selected columns. This also
allows the frequency enumeration to be changed to a tuple of digits. -/
theorem conditionedColumns {J : Type*} [DecidableEq J] (e : J ↪ F)
    (A : Matrix I F ℂ) (D : Matrix F I ℂ) (hDA : D * A = 1) :
    D.submatrix e id * A.submatrix id e = 1 := by
  ext i j
  have h := congrArg (fun M => M (e i) (e j)) hDA
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    e.injective.eq_iff] using h

private theorem factor_mul_bound {J K T : Type*} [Fintype K]
    (A : Matrix J K ℂ) (D : Matrix K T ℂ) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖D i j‖ ≤ b) (i : J) (j : T) :
    ‖(A * D) i j‖ ≤ Fintype.card K * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : K, a * b := by
      refine Finset.sum_le_sum ?_
      intro k _
      rw [norm_mul]
      exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
    _ = _ := by simp

/-- Lines 511–523. Compose the conditioned selection columns with the
Fourier basis. Bounds remain valid for a rectangular left inverse. -/
theorem conditionedFactor (A : Matrix I (R → Fin N) ℂ)
    (D : Matrix (R → Fin N) I ℂ) (hDA : D * A = 1) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖D i j‖ ≤ b) :
    ∃ L : Matrix I (R → Fin N) ℂ, ∃ P : Matrix (R → Fin N) I ℂ,
      P * L = 1 ∧ L = A * tensorWave R N ∧ P = (tensorWave R N)⁻¹ * D ∧
      (∀ i j, ‖L i j‖ ≤ Fintype.card (R → Fin N) * a) ∧
      ∀ i j, ‖P i j‖ ≤ Fintype.card (R → Fin N) * b := by
  refine ⟨A * tensorWave R N, (tensorWave R N)⁻¹ * D, ?_, rfl, rfl, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDA, Matrix.one_mul,
      Matrix.inv_eq_left_inv (tensorWave_left_inv R N)]
    exact tensorWave_left_inv R N
  · intro i j
    simpa only [mul_one] using factor_mul_bound A (tensorWave R N) ha
      (fun x y => (tensorWave_norm x y).le) i j
  · intro i j
    simpa only [one_mul] using factor_mul_bound (tensorWave R N)⁻¹ D
      (fun x y => tensorWave_inv_norm_le x y) hb i j

theorem conditionedFactor_of_sampling [DecidableEq I] (e : (R → Fin N) ↪ F)
    (A : Matrix I F ℂ) {a b : ℝ}
    (h : ∃ D : Matrix F I ℂ, D * A = 1 ∧ A * D = 1 ∧
      (∀ i j, ‖A i j‖ ≤ a) ∧ ∀ i j, ‖D i j‖ ≤ b) :
    ∃ P : Matrix (R → Fin N) I ℂ,
      P * (A.submatrix id e * tensorWave R N) = 1 ∧
      (∀ i j, ‖(A.submatrix id e * tensorWave R N) i j‖ ≤ Fintype.card (R → Fin N) * a) ∧
      ∀ i j, ‖P i j‖ ≤ Fintype.card (R → Fin N) * b := by
  obtain ⟨D, hDA, _, ha, hb⟩ := h
  obtain ⟨L, P, hPL, rfl, _, hL, hP⟩ := conditionedFactor _ _
    (conditionedColumns e A D hDA) (fun i j => ha i (e j)) (fun i j => hb (e i) j)
  exact ⟨P, hPL, hL, hP⟩

end Q484.Compression
