import Q484.PositiveSection.Affine

namespace Q484.Tubes
open Q484.PositiveSection

variable {F B I E : Type*} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B]
  [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_frame_weight (z : I → B) (φ : E → B →ₐ[F] ℂ) (M : ℕ) (x : E)
    (hφ : ∀ i, ContDiffAt ℝ 1 (fun y => φ y (z i)) x) :
    ContDiffAt ℝ 1 (fun y => ((Real.sqrt (1 + ∑ i, ‖φ y (z i)‖ ^ 2))⁻¹ : ℝ) ^ M) x := by
  have hs : ContDiffAt ℝ 1 (fun y => 1 + ∑ i, ‖φ y (z i)‖ ^ 2) x :=
    contDiffAt_const.add (ContDiffAt.sum (f := fun i y => ‖φ y (z i)‖ ^ 2)
      (fun i _ => (hφ i).norm_sq ℂ))
  exact ((hs.sqrt (by dsimp; positivity)).inv (by dsimp; positivity)).pow M

theorem norm_affineEval_weight (z : I → B) (M : ℕ) (s : B) (φ : B →ₐ[F] ℂ) :
    ‖affineEval z M s φ‖ =
      ((Real.sqrt (1 + ∑ i, ‖φ (z i)‖ ^ 2))⁻¹ : ℝ) ^ M * ‖φ s‖ := by
  unfold affineEval frame
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_comm]

end Q484.Tubes
