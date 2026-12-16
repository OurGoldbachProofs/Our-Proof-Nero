import Q484.Compression.Corner
import Q484.Compression.Substitution

namespace Q484.Compression

open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def cornerMatrix (ρ : ι → ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.of fun q c => cornerWeight ρ q c

private theorem corner_all_subsets :
    (univ : Finset ι).powerset = (univ : Finset (Finset ι)) := by
  ext q
  simp

theorem cornerMatrix_apply_labels (ρ : ι → ℂ) (η : Finset ι → ℂ) :
    (cornerMatrix ρ).mulVec η = cornerChange univ ρ η := by
  funext q
  unfold cornerChange
  rw [corner_all_subsets]
  rfl

theorem cornerMatrix_neg_mul (ρ : ι → ℂ) :
    cornerMatrix (-ρ) * cornerMatrix ρ = 1 := by
  ext q c
  let η : Finset ι → ℂ := fun i => if i = c then 1 else 0
  have h := corner_inverse univ ρ η q (subset_univ q)
  rw [← cornerMatrix_apply_labels, ← cornerMatrix_apply_labels, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec, dotProduct, η, Matrix.one_apply] using h

theorem cornerMatrix_mul_neg (ρ : ι → ℂ) :
    cornerMatrix ρ * cornerMatrix (-ρ) = 1 := by
  simpa only [neg_neg] using cornerMatrix_neg_mul (-ρ)

theorem cornerLinear_full (ρ : ι → ℂ) :
    linearFormSub (cornerMatrix ρ) univ = X univ := by
  unfold linearFormSub
  rw [sum_eq_single_of_mem univ (mem_univ _)]
  · simp [cornerMatrix, cornerWeight]
  · intro c _ hc
    have hn : ¬ (univ : Finset ι) ⊆ c :=
      fun h => hc (Subset.antisymm (subset_univ c) h)
    simp [cornerMatrix, cornerWeight, hn]

theorem cornerLinear_homogeneous (ρ : ι → ℂ) (m : Finset ι →₀ ℕ) :
    (aeval (linearFormSub (cornerMatrix ρ)) (monomial m (1 : ℂ))).IsHomogeneous m.degree :=
  substitution_homogeneous _ _

end Q484.Compression
