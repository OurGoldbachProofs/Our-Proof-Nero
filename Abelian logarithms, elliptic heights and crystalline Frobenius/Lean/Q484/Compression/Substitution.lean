import Mathlib

namespace Q484.Compression

open MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- Linear substitution on the combined proper and full Taylor variables. -/
noncomputable def linearFormSub (A : Matrix σ σ ℂ) (i : σ) : MvPolynomial σ ℂ :=
  ∑ j, C (A i j) * X j

theorem linearFormSub_homogeneous (A : Matrix σ σ ℂ) (i : σ) :
    (linearFormSub A i).IsHomogeneous 1 := by
  unfold linearFormSub
  exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (A i j) j

-- Lines 637–655 and 669–674. The zero image is allowed.
theorem substitution_homogeneous (A : Matrix σ σ ℂ) (m : σ →₀ ℕ) :
    (aeval (linearFormSub A) (monomial m (1 : ℂ))).IsHomogeneous m.degree := by
  have hm : (monomial m (1 : ℂ)).IsHomogeneous m.degree :=
    isHomogeneous_monomial _ rfl
  simpa only [one_mul] using hm.aeval (linearFormSub A) (linearFormSub_homogeneous A)

end Q484.Compression
