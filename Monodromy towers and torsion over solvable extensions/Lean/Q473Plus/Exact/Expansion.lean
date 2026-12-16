import Q473Plus.Exact.Series

namespace Q473Plus.Exact
open Matrix
variable {K ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem rowExpansion [CommRing K] (A B : Matrix ι ι K) (r c : κ → ι) :
    ((A*B).submatrix r c).det =
      ∑ f : κ → ι, (∏ i, A (r i) (f i)) * (B.submatrix f c).det := by
  let D : (κ → K) [⋀^κ]→ₗ[K] K := Matrix.detRowAlternating
  let v : κ → ι → κ → K := fun i j => A (r i) j • (fun k => B j (c k))
  have rows : (A*B).submatrix r c = Matrix.of (fun i => ∑ j, v i j) := by
    ext i k
    simp [Matrix.mul_apply, v, Finset.sum_apply]
  rw [rows]
  change D.toMultilinearMap (fun i => ∑ j, v i j) = _
  rw [D.toMultilinearMap.map_sum v]
  apply Finset.sum_congr rfl
  intro f _
  exact D.map_smul_univ (fun i => A (r i) (f i)) (B.submatrix f c)

theorem diagonalExpansion [CommRing K] (A B : Matrix ι ι K) (d : ι → K) (r c : κ → ι) :
    ((A*diagonal d*B).submatrix r c).det =
      ∑ f : κ → ι, ((∏ i, A (r i) (f i)) * (B.submatrix f c).det) * ∏ i, d (f i) := by
  rw [rowExpansion]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Matrix.mul_diagonal, Finset.prod_mul_distrib]
  ring

theorem minorBoundLeft [NormedField K] [IsUltrametricDist K]
    (A B : Matrix ι ι K) (r c : κ → ι) (C b : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (entry : ∀ i j, ‖A i j‖ ≤ C)
    (minor : ∀ f : κ → ι, Function.Injective f → ‖(B.submatrix f c).det‖ ≤ b) :
    ‖((A*B).submatrix r c).det‖ ≤ C ^ Fintype.card κ * b := by
  rw [rowExpansion]
  apply ultrametricSeries (hasSum_fintype _) (by positivity)
  intro f
  by_cases hf : Function.Injective f
  · rw [norm_mul, norm_prod]
    apply mul_le_mul _ (minor f hf) (norm_nonneg _) (by positivity)
    calc
      _ ≤ ∏ _i : κ, C := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => entry (r i) (f i))
      _ = _ := by simp
  · unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i,j,he,hne⟩ := hf
    have zero : (B.submatrix f c).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext k; simp [he])
    rw [zero, mul_zero, norm_zero]
    positivity

theorem minorBoundRight [NormedField K] [IsUltrametricDist K]
    (A B : Matrix ι ι K) (r c : κ → ι) (C b : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (entry : ∀ i j, ‖A i j‖ ≤ C)
    (minor : ∀ f : κ → ι, Function.Injective f → ‖(B.submatrix r f).det‖ ≤ b) :
    ‖((B*A).submatrix r c).det‖ ≤ C ^ Fintype.card κ * b := by
  rw [← Matrix.det_transpose]
  change ‖((B*A)ᵀ.submatrix c r).det‖ ≤ _
  rw [Matrix.transpose_mul]
  apply minorBoundLeft _ _ _ _ _ _ hC hb (fun i j => entry j i)
  intro f hf
  change ‖(B.submatrix r f)ᵀ.det‖ ≤ b
  rw [Matrix.det_transpose]
  exact minor _ hf

theorem minorBoundBoth [NormedField K] [IsUltrametricDist K]
    (A D B : Matrix ι ι K) (r c : κ → ι) (C b : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (left : ∀ i j, ‖A i j‖ ≤ C) (right : ∀ i j, ‖B i j‖ ≤ C)
    (minor : ∀ f g : κ → ι, Function.Injective f → Function.Injective g →
      ‖(D.submatrix f g).det‖ ≤ b) :
    ‖((A*D*B).submatrix r c).det‖ ≤ C ^ Fintype.card κ * (C ^ Fintype.card κ * b) := by
  apply minorBoundRight _ _ _ _ _ _ hC (by positivity) right
  intro g hg
  exact minorBoundLeft A D r g C b hC hb left (fun f hf => minor f g hf hg)

end Q473Plus.Exact
