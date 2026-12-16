import Q473Plus.Exact.Expansion

namespace Q473Plus.Exact
open Matrix
variable {K ι κ : Type*} [NormedField K] [IsUltrametricDist K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem principalDiagonal (d : ι → K) (f : κ → ι) (hf : Function.Injective f) :
    ((diagonal d).submatrix f f).det = ∏ i, d (f i) := by
  have eq : (diagonal d).submatrix f f = diagonal (fun i => d (f i)) := by
    ext i j
    simp [Matrix.diagonal_apply,hf.eq_iff]
  rw [eq,Matrix.det_diagonal]

theorem diagonalMinorNorm (d : ι → K) (f g : κ → ι) :
    ‖((diagonal d).submatrix f g).det‖ ≤ ‖∏ i, d (g i)‖ := by
  rw [Matrix.det_apply]
  apply ultrametricSeries (hasSum_fintype _) (norm_nonneg _)
  intro σ
  by_cases h : ∀ i, f (σ i) = g i
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs,Matrix.diagonal_apply,h,Units.smul_def]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have z : ∏ j, (diagonal d).submatrix f g (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.diagonal_apply,hi])
    rw [z, smul_zero, norm_zero]
    exact norm_nonneg _

theorem transformedUpper (A B : Matrix ι ι K) (d : ι → K) (r c : κ → ι)
    (C b : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (left : ∀ i j, ‖A i j‖ ≤ C) (right : ∀ i j, ‖B i j‖ ≤ C)
    (bound : ∀ f : κ → ι, Function.Injective f → ‖∏ i, d (f i)‖ ≤ b) :
    ‖((A*diagonal d*B).submatrix r c).det‖ ≤
      C ^ Fintype.card κ * (C ^ Fintype.card κ * b) :=
  minorBoundBoth A (diagonal d) B r c C b hC hb left right
    (fun f g _ hg => (diagonalMinorNorm d f g).trans (bound g hg))

theorem transformedLower (A B U V : Matrix ι ι K) (d : ι → K) (r : κ → ι)
    (hr : Function.Injective r) (ua : U*A = 1) (bv : B*V = 1)
    (C b : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (left : ∀ i j, ‖U i j‖ ≤ C) (right : ∀ i j, ‖V i j‖ ≤ C)
    (bound : ∀ f g : κ → ι, Function.Injective f → Function.Injective g →
      ‖((A*diagonal d*B).submatrix f g).det‖ ≤ b) :
    ‖∏ i, d (r i)‖ ≤ C ^ Fintype.card κ * (C ^ Fintype.card κ * b) := by
  have h := minorBoundBoth U (A*diagonal d*B) V r r C b hC hb left right bound
  have eq : U * (A*diagonal d*B) * V = diagonal d := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ua, Matrix.one_mul, Matrix.mul_assoc, bv,
      Matrix.mul_one]
  rw [eq,principalDiagonal d r hr] at h
  exact h

end Q473Plus.Exact
