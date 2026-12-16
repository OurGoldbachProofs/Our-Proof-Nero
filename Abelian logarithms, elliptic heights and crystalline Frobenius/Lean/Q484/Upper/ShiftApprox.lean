import Q484.Smooth.GridFromShifts
import Q484.Smooth.WeightedError
import Q484.Smooth.ChainError

namespace Q484.Upper
open Q484.Smooth

/-- The shift bounds of grid_from_shifts applied on each matrix factor.
The decomposition into factors, the matching wave weights and the simultaneous
selection maps in selectedChain remain separate inputs. A bound on the full
matrix alone does not supply bounds on its factors. -/
theorem shiftApprox {K J : Type*} [Field K] {X : J → Type*} {m s : ℕ}
    (σ : K →+* ℂ) (x : ℝ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t k, k ∈ waveIndices x →
      |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (E : Fin (m*s) × Bool → ℤ → ∀ j, Matrix (X j) (X j) ℂ)
    (Z : Fin (m*s) × Bool → ℤ → ∀ j, Matrix (X j) (X j) K)
    (C : Fin (m*s) × Bool → ∀ j, Matrix (X j) (X j) K)
    (w : Fin (m*s) × Bool → ℕ → ℂ) (v : Fin (m*s) × Bool → ℕ → K)
    (B D ε b δ : J → ℝ) (η : ℝ)
    (he : ∀ t a, |a| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ j y z, ‖E t a j y z - σ (Z t a j y z)‖ ≤ ε j)
    (hz : ∀ t a, |a| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ j y z, ‖σ (Z t a j y z)‖ ≤ B j)
    (hc : ∀ t j y z, ‖σ (C t j y z)‖ ≤ D j)
    (hw : ∀ t k, k ∈ waveIndices x → ‖w t k‖ ≤ 1)
    (hv : ∀ t k, k ∈ waveIndices x → ‖w t k - σ (v t k)‖ ≤ η)
    (hb : ∀ j, ((waveIndices x).card : ℝ) * (ε j + B j) + D j +
      ((waveIndices x).card : ℝ) * (ε j + η * B j) ≤ b j)
    (hd : ∀ j, ((waveIndices x).card : ℝ) * (ε j + η * B j) ≤ δ j * b j) :
    ∀ t j y z, entryApprox (b j) (δ j * b j)
      (σ (((∑ k ∈ waveIndices x, v t k • Z t (u t k) j) + C t j) y z))
      (((∑ k ∈ waveIndices x, w t k • E t (u t k) j) + (C t j).map σ) y z) := by
  intro t j y z
  let A := fun k => (Z t (u t k) j).map σ
  let T := fun k => E t (u t k) j
  have e : ∀ k ∈ waveIndices x, ∀ a c, ‖T k a c - A k a c‖ ≤ ε j :=
    fun k hk => he t _ (hu t k hk) j
  have z' : ∀ k ∈ waveIndices x, ∀ a c, ‖A k a c‖ ≤ B j :=
    fun k hk => hz t _ (hu t k hk) j
  let actual := (∑ k ∈ waveIndices x, σ (v t k) • A k) y z + σ (C t j y z)
  let model := (∑ k ∈ waveIndices x, w t k • T k) y z + σ (C t j y z)
  have eq : σ (((∑ k ∈ waveIndices x, v t k • Z t (u t k) j) + C t j) y z) = actual := by
    simp only [actual, A, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_sum, map_mul, Matrix.map_apply]
  rw [eq]
  change entryApprox (b j) (δ j * b j) actual model
  have hm : ‖model‖ ≤ ((waveIndices x).card : ℝ) * (ε j + B j) + D j :=
    (norm_add_le _ _).trans (add_le_add
      (weighted_entry_norm _ (w t) T A (hw t) e z' y z) (hc t j y z))
  have herr : ‖actual - model‖ ≤ ((waveIndices x).card : ℝ) * (ε j + η * B j) := by
    rw [norm_sub_rev]
    unfold model actual
    rw [add_sub_add_right_eq_sub]
    exact weighted_error _ (w t) (fun k => σ (v t k)) T A (hw t) (hv t) e z' y z
  have ha := norm_add_le (actual - model) model
  rw [sub_add_cancel] at ha
  exact ⟨by linarith [hb j], by linarith [hb j, norm_nonneg (actual - model)], herr.trans (hd j)⟩

end Q484.Upper
