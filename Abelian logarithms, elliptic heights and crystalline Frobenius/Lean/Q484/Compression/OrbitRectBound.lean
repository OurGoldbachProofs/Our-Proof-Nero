import Q484.Compression.OrbitRect

namespace Q484.Compression

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

theorem orbit_change_rect_bound {Z : Type*} [Fintype Z] [DecidableEq Z] (e : Z ≃ Y) (C : Matrix X Z ℂ) (R : Matrix Z X ℂ)
    (hRC : R * C = 1) (hCR : C * R = 1) (a b : ℝ)
    (hc : ∀ x z, ‖C x z‖ ≤ a) (hr : ∀ z x, ‖R z x‖ ≤ b) :
    ∃ U : Matrix Y X ℂ, ∃ W : Matrix X Y ℂ, W * U = 1 ∧
      (∀ y x, ‖U y x‖ ≤ b) ∧ (∀ x y, ‖W x y‖ ≤ a) ∧
      ∀ A : Matrix Z Z ℂ, U * (C * A * R) * W = A.submatrix e.symm e.symm := by
  refine ⟨R.submatrix e.symm id, C.submatrix id e.symm, ?_,
    fun y x => hr (e.symm y) x, fun x y => hc x (e.symm y), ?_⟩
  · rw [← hCR]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact e.symm.sum_comp (fun k => C i k * R k j)
  · intro A
    change (R * (C * A * R) * C).submatrix e.symm e.symm = _
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hRC, Matrix.one_mul,
      Matrix.mul_assoc A, hRC, Matrix.mul_one]

end Q484.Compression


