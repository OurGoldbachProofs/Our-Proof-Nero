import Q484.Compression.RetainedRank
import Q484.Compression.LinearBounds

namespace Q484.Compression

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (m J : ℕ) {A : Matrix σ σ ℂ} {R : ℝ}

theorem retainedMatrix_subEnd_degree_bound (hR : 0 ≤ R) (hA : ∀ i j, ‖A i j‖ ≤ R)
    (a b : RetainedBox full m J) :
    ‖retainedMatrix full m J (subEnd A) a b‖ ≤
      (Fintype.card σ * R) ^ b.val.val.degree :=
  substitution_coeff_norm_le hR hA b.val.val a.val.val

/-- The maximum also covers substitutions of norm less than one and the
constant monomial. The retained total degrees are strictly below the cutoff. -/
theorem retainedMatrix_subEnd_bound (hR : 0 ≤ R) (hA : ∀ i j, ‖A i j‖ ≤ R)
    (a b : RetainedBox full m J) :
    ‖retainedMatrix full m J (subEnd A) a b‖ ≤
      (max 1 (Fintype.card σ * R)) ^ (J + full.card * (m-1) - 1) := by
  refine (retainedMatrix_subEnd_degree_bound full m J hR hA a b).trans ?_
  refine (pow_le_pow_left₀ (by positivity) (le_max_right (1 : ℝ) _) _).trans ?_
  apply pow_le_pow_right₀ (le_max_left _ _)
  have h := b.val.degree_lt
  omega

end Q484.Compression
