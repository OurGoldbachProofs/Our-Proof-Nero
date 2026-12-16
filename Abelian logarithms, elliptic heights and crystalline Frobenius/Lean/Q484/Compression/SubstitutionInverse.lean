import Q484.Compression.Substitution

namespace Q484.Compression

open MvPolynomial

noncomputable section

variable {σ : Type*} [Fintype σ]

theorem linearSub_comp (A B : Matrix σ σ ℂ) (i : σ) :
    aeval (linearFormSub B) (linearFormSub A i) = linearFormSub (A * B) i := by
  unfold linearFormSub
  simp only [map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  rfl

theorem linearSub_cancel [DecidableEq σ] (A B : Matrix σ σ ℂ) (h : A * B = 1) :
    (aeval (linearFormSub B)).comp (aeval (linearFormSub A)) =
      AlgHom.id ℂ (MvPolynomial σ ℂ) := by
  ext i : 1
  rw [AlgHom.comp_apply, aeval_X, linearSub_comp, h, AlgHom.id_apply]
  simp [linearFormSub, Matrix.one_apply]

/-- Lines 653–659. Inversion before imposing the Taylor cutoffs. -/
def linearSubEquiv [DecidableEq σ] (A B : Matrix σ σ ℂ)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ :=
  AlgEquiv.ofAlgHom (aeval (linearFormSub A)) (aeval (linearFormSub B))
    (linearSub_cancel B A hBA) (linearSub_cancel A B hAB)

def fullPowerIdeal (full : Set σ) (m : ℕ) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span ((fun i => (X i : MvPolynomial σ ℂ) ^ m) '' full)

theorem linearSubIdeal (A : Matrix σ σ ℂ) (full : Set σ) (m : ℕ)
    (fixing : ∀ i ∈ full, linearFormSub A i = X i) :
    ∀ f ∈ fullPowerIdeal full m, aeval (linearFormSub A) f ∈ fullPowerIdeal full m := by
  have h : fullPowerIdeal full m ≤
      Ideal.comap (aeval (linearFormSub A)) (fullPowerIdeal full m) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, aeval_X, fixing i hi]
    exact Ideal.subset_span ⟨i, hi, rfl⟩
  exact fun _ hf => h hf

end
end Q484.Compression
