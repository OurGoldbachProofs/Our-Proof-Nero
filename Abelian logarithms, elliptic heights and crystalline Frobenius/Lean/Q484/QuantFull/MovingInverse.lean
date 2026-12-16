import Q484.Readout.JetBridge

namespace Q484.QuantTheta
open Q484.Main Q484.Readout Matrix

theorem movingInverse {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (e : Fin d ≃ Letter ι) {τ : ℂ} {U₀ : Matrix ι ι ℂ}
    (hτ : τ ≠ 0) (hu : U₀.det ≠ 0) (v : ι → ℂ) :
    let M := ((periodDiagonal τ U₀ * jetMatrix v).submatrix e e)ᵀ
    ∃ (V : Matrix (Fin d) (Fin d) ℂ) (B : ℝ), V * M = 1 ∧ 1 ≤ B ∧
      (∀ i j, ‖M i j‖ ≤ B) ∧ ∀ i j, ‖V i j‖ ≤ B := by
  intro M
  have hp : periodDiagonal τ U₀ * periodDiagonal τ⁻¹ U₀⁻¹ = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨⟨x,y,S⟩,he⟩ := (blockColumns (ι := ι) (K := ℂ)).surjective (Pi.single i 1)
    rw [← he, ← Matrix.mulVec_mulVec, periodDiagonal_apply, periodDiagonal_apply,
      Matrix.one_mulVec]
    simp only [← mul_assoc, mul_inv_cancel₀ hτ, one_mul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu), Matrix.one_mulVec]
  let V := (((jetMatrix v).adjugate * periodDiagonal τ⁻¹ U₀⁻¹).submatrix e e)ᵀ
  have hV : V * M = 1 := by
    unfold V M
    rw [← Matrix.transpose_mul, Matrix.submatrix_mul_equiv, Matrix.mul_assoc,
      ← Matrix.mul_assoc (jetMatrix v), Matrix.mul_adjugate, jetMatrix_det, one_smul,
      one_mul, hp, Matrix.submatrix_one_equiv, Matrix.transpose_one]
  let bound := fun A : Matrix (Fin d) (Fin d) ℂ => ‖fun i j => A i j‖
  have hb (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ‖A i j‖ ≤ bound A :=
    (norm_le_pi_norm (fun t => A i t) j).trans (norm_le_pi_norm (fun s t => A s t) i)
  exact ⟨V,max 1 (max (bound M) (bound V)),hV,le_max_left _ _,
    fun i j => (hb M i j).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun i j => (hb V i j).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Q484.QuantTheta
