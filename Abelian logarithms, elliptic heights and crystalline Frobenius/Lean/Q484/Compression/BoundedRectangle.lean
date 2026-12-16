import Q484.Compression.FourierBounds
import Q484.Compression.ColumnBounds
import Q484.Compression.ActionMatrix
import Q484.Compression.FourierMatrix
import Q484.Compression.Inverse
import Q484.Compression.Transport

namespace Q484.Compression

variable {T G I : Type*} [AddCommGroup T] [AddCommGroup G]
  [Fintype T] [Fintype G] [Fintype I]
  [DecidableEq T] [DecidableEq G] [DecidableEq I]
  [DecidableEq (AddChar T ℂ)] [DecidableEq (AddChar G ℂ)] {m : ℕ}

private theorem boundedEntryMul {A B C : Type*} [Fintype B]
    (U : Matrix A B ℂ) (V : Matrix B C ℂ) (r s : ℝ)
    (hu : ∀ i j, ‖U i j‖ ≤ r) (hv : ∀ i j, ‖V i j‖ ≤ s) (i : A) (j : C) :
    ‖(U * V) i j‖ ≤ Fintype.card B * (r * s) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : B, r * s := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hu i k) (hv k j) (norm_nonneg _) ((norm_nonneg _).trans (hu i k))
    _ = _ := by simp

set_option maxHeartbeats 1400000 in
/-- One pair of maps works simultaneously for all scalar shifts and all
sets of discarded columns. Only the labels on retained pairs are required. -/
theorem bounded_rectangle (nodes : AddChar T ℂ → Fin m → ℂ)
    (R ε : ℝ) (hR : 1 ≤ R) (hε : 0 < ε) (hs : ∀ φ k, ‖nodes φ k‖ ≤ R)
    (hg : ∀ φ i j, i ≠ j → ε ≤ ‖nodes φ j - nodes φ i‖)
    (e : (AddChar T ℂ × Fin m) ↪ (I × G)) :
    ∃ i : Matrix (I × AddChar G ℂ) (T × Fin m) ℂ,
    ∃ p : Matrix (T × Fin m) (I × AddChar G ℂ) ℂ,
    p * i = 1 ∧
    (∀ x y, ‖i x y‖ ≤ Fintype.card (AddChar T ℂ × Fin m) *
      (1 * (((R+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ)))) ∧
    (∀ x y, ‖p x y‖ ≤ Fintype.card (AddChar T ℂ × Fin m) * (R ^ m * 1)) ∧
    ∀ (a : G) (χ : AddChar T ℂ) (c δ : ℂ) (bad : Finset (I × G)),
      (∀ j ∉ bad, ∃ x z, e x = j ∧ e z = blockTranslation a j ∧
        (∀ t, z.1 t = x.1 t * χ t) ∧ nodes z.1 z.2 = nodes x.1 x.2 + δ) →
      (i * truncatedProductMatrix (m := m)
        (fun t k => c * χ t * δ ^ k.val / (k.val.factorial : ℂ)) * p -
        Matrix.diagonal (fun q : I × AddChar G ℂ => c * q.2 (-a))).rank ≤ bad.card := by
  have sep (φ : AddChar T ℂ) : Function.Injective (nodes φ) := by
    intro i j hij
    by_contra ne
    have h := hg φ i j ne
    rw [hij, sub_self, norm_zero] at h
    exact hε.not_ge h
  obtain ⟨V, hV, hU⟩ := exists_inverse_of_mulVec_bijective _
    (rectangleColumns_bijective sep)
  refine ⟨blockFourierMatrix I G * (inclusion e * V),
    rectangleColumns nodes * (inclusion e).transpose * blockFourierInverse I G,
    mode_retraction e _ _ hU _ _ (blockFourierInverse_mul_matrix I G), ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]
    apply boundedEntryMul _ _ _ _ _ (rectangleColumns_inverse_norm_le hR hs hε hg hU)
    intro x y
    simpa [Matrix.mul_apply, inclusion] using norm_blockFourierMatrix_le_one x (e y)
  · rw [Matrix.mul_assoc]
    apply boundedEntryMul _ _ _ _ (rectangleColumns_norm_le hR hs)
    intro x y
    simpa [Matrix.mul_apply, inclusion] using norm_blockFourierInverse_le_one (e x) y
  intro a χ c δ bad good
  rw [← blockFourierMatrix_conjugate I G a c]
  apply mode_rank e _ _ hV _ _ _ (blockTranslation a) c bad
  intro j hj
  obtain ⟨x,z,hx,hz,hχ,hδ⟩ := good j hj
  exact ⟨x,z,hx,hz,truncatedProductMatrix_rectangleColumns nodes x z χ c δ hχ hδ⟩

end Q484.Compression


