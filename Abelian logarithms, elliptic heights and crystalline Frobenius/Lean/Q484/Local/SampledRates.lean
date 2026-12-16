import Q484.PositiveSection.LetterRates
import Q484.Local.SampledLetterBounds

namespace Q484.Local
open NumberField Q484.Division Q484.Smooth Q484.Criterion Q484.PositiveSection

theorem sampledRates {K F I S T : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (letter : S → Matrix I I F) {k : ℕ}
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → S)
    (m₂ : ℕ) {W m₁ : ℝ} (hw : W ≤ m₁) (hr : letterRates p place W letter) :
    ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ W * Real.log 2 ∧
      (∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (letter (encode t l) i j)) ∧
      (∀ t l, boundedLetter m₂ l → ∀ τ : F →+* ℂ, ∀ i j,
        ‖τ (letter (encode t l) i j)‖ ≤ (2 : ℝ)^W) ∧
      ∀ v t l, boundedLetter m₂ l → ∀ i j,
        ‖algebraMap F (receiveField F p place v) (letter (encode t l) i j)‖ ≤ (2 : ℝ)^m₁ := by
  obtain ⟨hz,ha,J,hJ,hn,hc⟩ := hr
  exact ⟨J,hJ,hn,fun t l _ => hc (encode t l),fun t l _ τ => ha τ (encode t l),
    fun v t l _ i j => (hz v (encode t l) i j).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw)⟩

end Q484.Local
