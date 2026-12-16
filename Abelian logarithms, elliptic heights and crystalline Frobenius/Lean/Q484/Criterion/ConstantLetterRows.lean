import Q484.Criterion.CorrectedMass
import Q484.PositiveSection.LetterGoodArchCost

namespace Q484.Criterion
open NumberField MvPolynomial
open scoped Classical

theorem constantLetterRows {F I D S V : Type} [Field F] [NumberField F]
    (raw : S → Matrix (I × D) (I × D) F)
    (hblock : ∀ u (i j : I × D), i.1 ≠ j.1 → raw u i j = 0)
    (good : InfinitePlace F → I → Prop) (a : InfinitePlace F → ℝ)
    (reg : ∀ l u i, good l i → ∀ k r, ‖l.embedding (raw u (i,k) (i,r))‖ ≤ (2 : ℝ)^a l) :
    let shift := fun u => (raw u).map (C : F →+* MvPolynomial V F)
    (∀ u i j, (shift u i j).totalDegree ≤ 0) ∧
    (∀ u (i j : I × D), i.1 ≠ j.1 → shift u i j = 0) ∧
    (∀ (l : InfinitePlace F) u (d : V →₀ ℕ) i, good l i → ∀ k r,
      ‖l.embedding ((shift u (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ)^a l) := by
  intro shift
  refine ⟨by simp [shift], ?_, ?_⟩
  · intro u i j h
    simp [shift,hblock u i j h]
  · intro l u d i hi k r
    by_cases h : d = 0
    · subst d
      simpa [shift] using reg l u i hi k r
    · simp [shift,MvPolynomial.coeff_C,h,Ne.symm h]
      <;> positivity

theorem constantCorrectedMass {F I V : Type} [Field F] [NumberField F] [Fintype I] [Fintype V]
    (raw corr : Matrix I I F) (τ : F →ₐ[ℚ] ℂ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ i j, ‖(InfinitePlace.mk τ.toRingHom).embedding ((raw * corr) i j)‖ ≤ B)
    (i j : I) :
    let p := (raw.map (C : F →+* MvPolynomial V F) * corr.map (C : F →+* MvPolynomial V F) :
      Matrix I I (MvPolynomial V F)) i j
    p.totalDegree ≤ 0 ∧ ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ B := by
  have he : ∀ i j (d : V →₀ ℕ), ‖(InfinitePlace.mk τ.toRingHom).embedding
      (((raw.map (C : F →+* MvPolynomial V F)).map (fun q => q.coeff d) * corr :
        Matrix I I F) i j)‖ ≤ B := by
    intro r s d
    by_cases hd : d = 0
    · subst d
      simpa [Matrix.mul_apply] using h r s
    · simpa [Matrix.mul_apply,MvPolynomial.coeff_C,hd,Ne.symm hd] using hb
  simpa using correctedProductMass (raw.map (C : F →+* MvPolynomial V F)) corr 0
    (by simp) τ B hb he i j

end Q484.Criterion
