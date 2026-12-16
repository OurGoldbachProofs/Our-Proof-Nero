import Q484.Corners.BoxReorder

namespace Q484.Corners

theorem boxRegister_bound (P : Type) [DecidableEq P] {W I : Type}
    (mat : Matrix (W × I) (W × I) ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hm : ∀ i j, ‖mat i j‖ ≤ M) :
    ∀ i j, ‖boxRegister P mat i j‖ ≤ M := by
  intro i j
  simp only [boxRegister, Matrix.of_apply]
  split
  · exact hm _ _
  · simpa using hM

theorem boxRegister_support (P : Type) [DecidableEq P] {W I G : Type}
    (mat : Matrix (W × I) (W × I) ℂ) (origin : W × I → G)
    (hs : ∀ i j, mat i j ≠ 0 → origin i = origin j) :
    ∀ i j, boxRegister P mat i j ≠ 0 →
      i.1.1 = j.1.1 ∧ origin (i.1.2,i.2) = origin (j.1.2,j.2) := by
  intro i j hij
  simp only [boxRegister, Matrix.of_apply] at hij
  split at hij
  · exact ⟨by assumption, hs _ _ hij⟩
  · exact (hij rfl).elim

end Q484.Corners
