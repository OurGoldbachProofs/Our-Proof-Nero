import Q484.Projection.CompactGrowth
import Q484.PositiveSection.Affine

namespace Q484.Projection
open Q484.PositiveSection

variable {F B I : Type} {J : Type*} [Field F] [CommRing B] [Algebra F B]
    [Fintype I] [Finite J] [Algebra F ℂ]

theorem frameCoordinate (z : I → B) (φ : B →ₐ[F] ℂ) (i : I) :
    ‖φ (z i)‖ ≤ ‖frame z φ‖⁻¹ := by
  classical
  unfold frame
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_inv]
  have hs : ‖φ (z i)‖ ^ 2 ≤ ∑ j, ‖φ (z j)‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖φ (z j)‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Real.sqrt_sq (norm_nonneg (φ (z i)))).symm.le.trans
    (Real.sqrt_le_sqrt (hs.trans (le_add_of_nonneg_left zero_le_one)))

theorem frameGrowth (z : I → B) (q : MvPolynomial I F →ₐ[F] B)
    (hq : Function.Surjective q) (hz : ∀ i, q (MvPolynomial.X i) = z i) (g : J → B) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ φ : B →ₐ[F] ℂ,
      η ≤ ‖frame z φ‖ → ∀ j, ‖φ (g j)‖ ≤ C * (η⁻¹) ^ d := by
  choose p hp using fun j => hq (g j)
  obtain ⟨C, hC, d, hd⟩ := polynomialGrowth (F := F) (σ := I) (MvPolynomial I F) p
  refine ⟨C, zero_lt_one.trans_le hC, d, ?_⟩
  intro η hη h1 φ hφ j
  have hr : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr h1
  have hh (i : I) : ‖(φ.comp q) (algebraMap (MvPolynomial I F) (MvPolynomial I F)
      (MvPolynomial.X i))‖ ≤ η⁻¹ := by
    change ‖φ (q (MvPolynomial.X i))‖ ≤ _
    rw [hz]
    exact (frameCoordinate z φ i).trans ((inv_le_inv₀ (hη.trans_le hφ) hη).mpr hφ)
  have hb := hd η⁻¹ hr (φ.comp q) hh j
  change ‖φ (q (p j))‖ ≤ _ at hb
  rwa [hp] at hb

end Q484.Projection
