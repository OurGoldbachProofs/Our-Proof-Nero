import Q484.Readout.OrbitSeriesLetter

namespace Q484.Readout
open Q484.Smooth
open scoped NumberField

theorem actualGridFamily {K L T Λ Y : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    [Fintype Y] (τ : L →+* ℂ) (valid : Λ → Prop)
    (P : (L ≃ₐ[K] L) → T → Λ → Matrix Y Y ℂ)
    (I : Ideal (𝓞 L)) (B : ℝ) (r : ℕ) (δ : ℝ)
    (pick : ∀ t l, valid l → ∃ U : Matrix Y Y L,
      (∀ i j, IdealClears I (U i j)) ∧ (∀ (ψ : L →+* ℂ) i j, ‖ψ (U i j)‖ ≤ B) ∧
      ∀ g : L ≃ₐ[K] L, ∃ M E : Matrix Y Y ℂ,
        U.map (τ.comp g.toRingEquiv.toRingHom) = P g t l + M + E ∧ M.rank ≤ r ∧
        ∀ i j, ‖E i j‖ ≤ δ) :
    ∃ Z : T × Λ → Matrix Y Y L,
      (∀ t l, valid l → ∀ i j, IdealClears I (Z (t,l) i j)) ∧
      (∀ t l, valid l → ∀ (ψ : L →+* ℂ) i j, ‖ψ (Z (t,l) i j)‖ ≤ B) ∧
      (∀ t l, valid l → ∃ M E : Matrix Y Y ℂ,
        (Z (t,l)).map τ = P 1 t l + M + E ∧ M.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) ∧
      ∀ (g : L ≃ₐ[K] L) t l, valid l → ∃ M E : Matrix Y Y ℂ,
        (Z (t,l)).map (τ.comp g.toRingEquiv.toRingHom) = P g t l + M + E ∧ M.rank ≤ r ∧
        ∀ i j, ‖E i j‖ ≤ δ := by
  classical
  choose U hi hb hg using pick
  let Z : T × Λ → Matrix Y Y L := fun p => if h : valid p.2 then U p.1 p.2 h else 0
  have hz (t : T) (l : Λ) (h : valid l) : Z (t,l) = U t l h := by simp [Z,h]
  refine ⟨Z,?_,?_,?_,?_⟩
  · intro t l h
    rw [hz t l h]
    exact hi t l h
  · intro t l h
    rw [hz t l h]
    exact hb t l h
  · intro t l h
    rw [hz t l h]
    exact hg t l h 1
  · intro g t l h
    rw [hz t l h]
    exact hg t l h g

end Q484.Readout
