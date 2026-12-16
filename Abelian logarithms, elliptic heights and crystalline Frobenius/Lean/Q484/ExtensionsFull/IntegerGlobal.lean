import Q484.Criterion.CorrectedRegisterBounds

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Smooth Q484.Readout Q484.Tensor MvPolynomial

/-- Integer nodes need only a common absolute bound, with no spacing hypothesis. -/
theorem integer_grid_eval {F V : Type*} [Field F] {size d : ℕ} (τ : F →+* ℂ)
    (grid : V → Fin size → ℤ) (gridBound : ℝ)
    (hgrid : ∀ i j, |(grid i j : ℝ)| ≤ gridBound) (node : V → Fin size)
    (p : MvPolynomial V F) {M : ℝ} (hd : p.totalDegree ≤ d)
    (hm : (∑ e ∈ p.support, ‖τ (p.coeff e)‖) ≤ M) :
    ‖τ (eval (fun i => (grid i (node i) : F)) p)‖ ≤ M * (max 1 gridBound)^d := by
  refine wholeEvalBound τ _ _ (le_max_left _ _) ?_ hd hm
  intro i
  rw [map_intCast, Complex.norm_intCast]
  exact (hgrid i (node i)).trans (le_max_right _ _)

theorem corrected_sample_op_integer {F L I V : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ] [Fintype I] [DecidableEq I]
    {m s d size : ℕ} {coeffMass correction : ℝ}
    (y : ℝ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (shift : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Fin (m*s) × Bool → ℤ → Matrix I I F)
    (hu : ∀ t j, j ∈ waveIndices y → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊)
    (hd : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ i l,
      ((shift t z * (corr t z).map C : Matrix I I (MvPolynomial V F)) i l).totalDegree ≤ d)
    (hm : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ (τ : F →ₐ[ℚ] ℂ) i l,
      ∑ e ∈ ((shift t z * (corr t z).map C : Matrix I I (MvPolynomial V F)) i l).support,
        ‖τ (((shift t z * (corr t z).map C : Matrix I I (MvPolynomial V F)) i l).coeff e)‖ ≤ coeffMass)
    (hlift : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ (τ : F →ₐ[ℚ] ℂ) i l, ‖τ (lift t z i l)‖ ≤ correction)
    (grid : V → Fin size → ℤ) (gridBound : ℝ)
    (hgrid : ∀ i j, |(grid i j : ℝ)| ≤ gridBound)
    (k : V → Fin size) (φ : F →ₐ[L] ℂ) (t : Fin (m*s) × Bool) (j : ℕ) (hj : j ∈ waveIndices y)
    (i l : I) :
    ‖φ (eval (fun a => (grid a (k a) : F))
      ((shift t (u t j) * (corr t (u t j)).map C + (lift t (u t j)).map C :
        Matrix I I (MvPolynomial V F)) i l))‖ ≤ coeffMass * (max 1 gridBound) ^ d + correction := by
  let τ := φ.restrictScalars ℚ
  have hz := hu t j hj
  rw [Matrix.add_apply, map_add, map_add, Matrix.map_apply, eval_C]
  exact (norm_add_le _ _).trans (add_le_add
    (integer_grid_eval τ.toRingHom grid gridBound hgrid k _ (hd t _ hz i l)
      (hm t _ hz τ i l)) (hlift t _ hz τ i l))

end Q484.ExtensionsFull
