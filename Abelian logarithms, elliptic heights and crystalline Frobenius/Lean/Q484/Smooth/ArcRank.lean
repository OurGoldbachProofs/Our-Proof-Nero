import Q484.Smooth.Arcs
import Q484.Smooth.Convolve

namespace Q484.Smooth
open MeasureTheory
noncomputable section

/-- Factor a matrix with restricted row support through the listed indices. -/
theorem rank_gridRows {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (s : Finset ℕ) (h : ∀ i : Fin N, i.val ∉ s → ∀ j, A i j = 0) :
    A.rank ≤ s.card := by
  classical
  let L : Matrix (Fin N) (↥s) ℂ := Matrix.of fun i k =>
    if i.val = k.val then 1 else 0
  let R : Matrix (↥s) (Fin N) ℂ := Matrix.of fun k j =>
    if hk : k.val < N then A ⟨k.val, hk⟩ j else 0
  have he : A = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i.val ∈ s
    · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : ↥s)]
      · simp [L, R, i.isLt]
      · intro k _ hk
        have hn : i.val ≠ k.val := fun e => hk (Subtype.ext e.symm)
        simp [L, hn]
      · simp
    · rw [h i hi j]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hn : i.val ≠ k.val := fun e => hi (e.symm ▸ k.property)
      simp [L, hn]
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- Line 524, for either test at bit j with D = 2^(j-1). -/
theorem rank_correctedHalf_sub (μ : Measure ℝ) (K : ℝ → ℝ) (δ : ℝ)
    (b : Bool) (N D : ℕ) (hN : 0 < N) (hD : 0 < D) (hδ : 0 ≤ δ) :
    let phase := fun i : Fin N => (D : ℝ) * (i.val / (N : ℝ))
    let A : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal (fun i => (correctedHalf μ K δ b (phase i) : ℂ)) -
      Matrix.diagonal (fun i => (halfConvolution μ K b (phase i) : ℂ))
    (A.rank : ℝ) ≤ 8 * δ * N + 4 * D := by
  intro phase A
  have hs : A.rank ≤ (exceptionalGrid N (2 * D) δ).card := by
    apply rank_gridRows
    intro i hi j
    have ha : awayFromHalfJumps δ (phase i) :=
      gridAway_of_not_exceptional i.isLt hD hi
    by_cases hij : i = j
    · subst j
      simp [A, correctedHalf, ha]
    · simp [A, Matrix.diagonal_apply_ne _ hij]
  calc
    _ ≤ ((exceptionalGrid N (2 * D) δ).card : ℝ) := by exact_mod_cast hs
    _ ≤ _ := by
      have hc := exceptionalGrid_card N (2 * D) δ hN (by positivity) hδ
      push_cast at hc
      linarith only [hc]

end
end Q484.Smooth
