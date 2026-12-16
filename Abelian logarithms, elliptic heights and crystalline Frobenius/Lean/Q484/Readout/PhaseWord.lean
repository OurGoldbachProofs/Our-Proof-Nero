import Q484.Smooth.WordSplit
import Q484.Smooth.WordDen

namespace Q484.Readout
open Q484.Smooth
open scoped NumberField

/-- Keep one field word at all embeddings. The phase, rank correction and
error may vary with the embedding, while the letters and word do not. -/
theorem phaseWord {K I S T : Type*} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] {J : Ideal (𝓞 K)} {d : ℕ}
    (Z : S → Matrix I I K) (w : T → ℤ → List S)
    (hw : ∀ t u, (w t u).length ≤ d)
    (hd : ∀ l i j, IdealClears J (Z l i j))
    {B b δ : ℝ} (hB : 0 ≤ B) (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (hz : ∀ (τ : K →+* ℂ) l i j, ‖τ (Z l i j)‖ ≤ B)
    (P L ε : (K →+* ℂ) → S → Matrix I I ℂ)
    (hs : ∀ (τ : K →+* ℂ) l, (Z l).map τ = P τ l + L τ l + ε τ l)
    (hp : ∀ τ l i j, ‖P τ l i j‖ ≤ b)
    (hp' : ∀ τ l i j, ‖P τ l i j + ε τ l i j‖ ≤ b)
    (he : ∀ τ l i j, ‖ε τ l i j‖ ≤ δ) :
    ∃ E : (K →+* ℂ) → T → ℤ → Matrix I I ℂ,
      (∀ τ t u, (E τ t u - ((w t u).map (P τ)).prod).rank ≤
        ((w t u).map fun l => (L τ l).rank).sum) ∧
      (∀ τ t u i j, ‖E τ t u i j - τ (((w t u).map Z).prod i j)‖ ≤
        (Fintype.card I : ℝ)^(w t u).length * ((w t u).length + 1 : ℕ) *
          b^(w t u).length * δ) ∧
      (∀ t u i j, IdealClears (J^d) (((w t u).map Z).prod i j)) ∧
      ∀ (τ : K →+* ℂ) t u i j, ‖τ (((w t u).map Z).prod i j)‖ ≤
        ((Fintype.card I : ℝ) * B + 1)^d := by
  choose E hE herr using fun τ t u =>
    wordSplit τ Z (P τ) (L τ) (ε τ) (w t u) b δ hb hδ (hs τ) (hp τ) (hp' τ) (he τ)
  refine ⟨E, hE, ?_, fun t u => wordDen Z hd _ (hw t u),
    fun τ t u => wordSize Z τ hB (hz τ) _ (hw t u)⟩
  intro τ t u i j
  rw [norm_sub_rev]
  exact herr τ t u i j

end Q484.Readout

