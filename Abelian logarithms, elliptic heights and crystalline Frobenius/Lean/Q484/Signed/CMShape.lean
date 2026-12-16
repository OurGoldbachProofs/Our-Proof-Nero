import Q484.Crystal.CM

namespace Q484.Signed
variable {L : Type*} [Field L]
local notation "M₂" => Matrix (Fin 2) (Fin 2) L

/-- Swapping the eigenspaces makes the square scalar, even for singular J. -/
theorem cmSwapSquare (J : M₂) {a b : L} (hab : a ≠ b)
    (h : J * !![a, 0; 0, b] = !![b, 0; 0, a] * J) :
    J * J = (-J.det) • (1 : M₂) := by
  obtain ⟨h₀, h₁⟩ := Q484.Crystal.cm_anti_diagonal J hab h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, h₀, h₁, mul_comm]

theorem cmSwapNonzero (J : M₂) {a b : L} (hab : a ≠ b)
    (h : J * !![a, 0; 0, b] = !![b, 0; 0, a] * J) (hd : J.det ≠ 0) :
    J 0 1 ≠ 0 ∧ J 1 0 ≠ 0 ∧ J * J = (-J.det) • (1 : M₂) := by
  obtain ⟨h₀, h₁⟩ := Q484.Crystal.cm_anti_diagonal J hab h
  have hp : J 0 1 * J 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two, h₀, h₁] using hd
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hp
  exact ⟨hu, hv, cmSwapSquare J hab h⟩

/-- Commuting with a diagonal operator of simple spectrum preserves both lines. -/
theorem cmCommuteDiagonal (J : M₂) {a b : L} (hab : a ≠ b)
    (h : J * !![a, 0; 0, b] = !![a, 0; 0, b] * J) :
    J = !![J 0 0, 0; 0, J 1 1] := by
  have h₀ := congrArg (fun X : M₂ => X 0 1) h
  have h₁ := congrArg (fun X : M₂ => X 1 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  have hu : J 0 1 = 0 := (mul_eq_zero.mp (show J 0 1 * (b - a) = 0 by
    rw [mul_sub, h₀, mul_comm a, sub_self])).resolve_right (sub_ne_zero.mpr hab.symm)
  have hv : J 1 0 = 0 := (mul_eq_zero.mp (show J 1 0 * (a - b) = 0 by
    rw [mul_sub, h₁, mul_comm b, sub_self])).resolve_right (sub_ne_zero.mpr hab)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hu, hv]

end Q484.Signed
