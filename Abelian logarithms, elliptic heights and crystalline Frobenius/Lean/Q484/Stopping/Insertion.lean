import Q484.Stopping.StageCorrection

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}

noncomputable def insertPivot (e : Fin n ↪ κ) : (Fin n → ℂ) →ₗ[ℂ] (κ → ℂ) :=
  ∑ i, (LinearMap.single ℂ (fun _ : κ => ℂ) (e i)).comp (LinearMap.proj i)

theorem insertPivot_apply (e : Fin n ↪ κ) (y : Fin n → ℂ) :
    insertPivot e y = ∑ i, Pi.single (e i) (y i) := by
  simp [insertPivot, LinearMap.sum_apply]

theorem insertPivot_norm (e : Fin n ↪ κ) (y : Fin n → ℂ) :
    ‖insertPivot e y‖ ≤ ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  rw [insertPivot_apply, Finset.sum_apply]
  by_cases h : ∃ i, e i = a
  · obtain ⟨i,rfl⟩ := h
    simpa [Pi.single_apply, e.injective.eq_iff] using norm_le_pi_norm y i
  · push Not at h
    simp [Pi.single_apply, fun i => Ne.symm (h i)]

theorem insertPivot_matrix (f : Fin n → κ → ℤ) (e : Fin n ↪ κ) (y : Fin n → ℂ) :
    rowMap f (insertPivot e y) =
      (Matrix.of fun i j => (f i (e j) : ℂ)).mulVec y := by
  funext i
  rw [insertPivot_apply, map_sum, Finset.sum_apply]
  change (∑ j, integralForm ℂ (f i) (Pi.single (e j) (y j))) = _
  simp [integralForm_apply, Pi.single_apply, mul_ite, Matrix.mulVec, dotProduct]

end Q484.Stopping
