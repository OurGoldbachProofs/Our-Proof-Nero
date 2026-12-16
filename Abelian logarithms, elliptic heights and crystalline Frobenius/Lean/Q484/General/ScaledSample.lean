import Q484.Tensor.SliceMatrix
import Q484.Compression.ChainBudget
import Q484.Smooth.SliceWord

namespace Q484.General
open Q484.Tensor Q484.Compression Q484.Smooth MvPolynomial
variable {F X W Y : Type} [Field F] [Fintype X] [DecidableEq X] [Fintype Y] {n : ℕ}
set_option maxHeartbeats 1000000

theorem scaled_sample_error (τ : F →+* ℂ) (a : W → F) (scale : F)
    (poly : Fin n × Bool → Matrix X X (MvPolynomial W F))
    (out : Matrix Y X F) (input : Matrix X Y F)
    (B E : Fin n × Bool → Matrix X X ℂ) (R δ : ℝ)
    (h : ∀ t, ((poly t).map (eval a)).map τ = B t + E t)
    (he : ∀ t i j, ‖E t i j‖ ≤ δ)
    (ha : ∀ t i j, ‖((poly t).map (eval a)).map τ i j‖ + δ ≤ R)
    (ho : ∀ i j, ‖(τ scale • out.map τ) i j‖ ≤ R)
    (hi : ∀ i j, ‖input.map τ i j‖ ≤ R)
    (hd : 0 ≤ δ) (p : (Fin n → Bool) × Y) (q : Y) :
    ‖τ ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval a)) p q) -
      sliceMatrix B word (τ scale • out.map τ) (input.map τ) p q‖ ≤
      (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^n * ((n+1 : ℕ) : ℝ) * R^n) * δ := by
  let A := fun t => ((poly t).map (eval a)).map τ
  have hh (t i j) : entryApprox R δ (A t i j) (B t i j) := by
    have eq : A t i j - B t i j = E t i j := by
      simp only [A,h t,Matrix.add_apply,add_sub_cancel_left]
    have hb : B t i j = A t i j - E t i j := by rw [← eq]; abel
    refine ⟨(le_add_of_nonneg_right hd).trans (ha t i j), ?_, ?_⟩
    · rw [hb]
      exact (norm_sub_le _ _).trans ((add_le_add le_rfl (he t i j)).trans (ha t i j))
    · rw [eq]; exact he t i j
  have hs := slice_error A B word (τ scale • out.map τ) (input.map τ) R δ hh ho hi hd (p.1,p.2,q)
  have heq : τ ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval a)) p q) =
      sliceMatrix A word (τ scale • out.map τ) (input.map τ) p q := by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, sliceMatrix_map]
    change τ scale * ((sliceMatrix (fun t => (poly t).map (eval a)) word
      ((out.map C).map (eval a)) ((input.map C).map (eval a))).map τ) p q = _
    rw [sliceMatrix_map]
    have h₁ : (out.map C).map (eval a) = out := by ext; simp
    have h₂ : (input.map C).map (eval a) = input := by ext; simp
    rw [h₁,h₂]
    simp only [sliceMatrix, Matrix.of_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, A]
  rw [heq]
  simpa only [slice, sliceMatrix, Matrix.of_apply, Matrix.mul_assoc, word_length] using hs

end Q484.General


