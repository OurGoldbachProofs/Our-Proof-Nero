import Q484.Projection.FrameGrowth
import Q484.Tubes.Inverse

namespace Q484.Projection
open MvPolynomial Q484.PositiveSection

variable {F B I μ ν : Type} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B]
  [Fintype I] [Finite μ] [Finite ν]

theorem unit_frame (z : I → B) (φ : B →ₐ[F] ℂ) : ‖frame z φ‖ ≤ 1 := by
  unfold frame
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply inv_le_one_of_one_le₀
  exact (Real.sqrt_one.symm.le).trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))

theorem retained_coordinates (z : I → B) (q : MvPolynomial I F →ₐ[F] B)
    (hq : Function.Surjective q) (hz : ∀ i, q (X i) = z i)
    (t : μ → B) (w : ν → B) (δ : B) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ η : ℝ, 0 < η → ∀ φ : B →ₐ[F] ℂ,
      4 * η ≤ ‖frame z φ‖ → 4 * η ≤ ‖φ δ * frame z φ ^ k‖ → φ δ ≠ 0 ∧
      ∀ j : μ ⊕ ν ⊕ Unit, ‖Sum.elim (fun i => φ (t i))
        (Sum.elim (fun i => φ (w i)) (fun _ => (φ δ)⁻¹)) j‖ ≤
          max (C * ((4 * η)⁻¹) ^ d) (4 * η)⁻¹ := by
  obtain ⟨C, hC, d, hu⟩ := frameGrowth z q hq hz (Sum.elim t w)
  refine ⟨C, hC, d, fun η hη φ hh hδ => ?_⟩
  obtain ⟨hn, hi⟩ := Q484.Tubes.homogenized_inverse φ.toRingHom δ (frame z φ) k hη
    (unit_frame z φ) hδ
  have hb := hu (4 * η) (by positivity) (hh.trans (unit_frame z φ)) φ hh
  refine ⟨hn, ?_⟩
  rintro (j | j | j)
  · exact (hb (.inl j)).trans (le_max_left _ _)
  · exact (hb (.inr j)).trans (le_max_left _ _)
  · exact hi.trans (le_max_right _ _)

end Q484.Projection
