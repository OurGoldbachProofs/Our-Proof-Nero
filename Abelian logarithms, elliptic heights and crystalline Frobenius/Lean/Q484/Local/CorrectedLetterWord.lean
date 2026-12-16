import Q484.Local.LetterWord
import Q484.Local.CorrectedReceive
import Q484.Local.JointFiniteExact

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Smooth Q484.Criterion
open scoped NumberField

variable {Base F T Ξ I : Type} [Field Base] [NumberField Base] [Field F]
  [NumberField F] [Algebra Base F] [Fintype I] [DecidableEq I]

theorem correctedLetterWord {k : ℕ} (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (m₂ : ℕ) (letter : Ξ → Matrix I I F)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : T → ℤ → List Ξ)
    (hlen : ∀ t u, (digits t u).length ≤ k * (3 * 2^k))
    (hmem : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₂ l ∧ encode t l = a)
    (m₁ m : ℝ) (hm₁ : 0 ≤ m₁) (budget : (k * (3 * 2^k) : ℕ) * m₁ ≤ m)
    (U : Matrix I I F) (B t₀ c : ℕ) (f : FinitePlace F → ℝ) (H : ℝ)
    (hsize : max ((2 : ℝ)^B) ((2 : ℝ)^H * (t₀.factorial : ℝ)^c) ≤ (2 : ℝ)^m₁)
    (hf : ∀ w : FinitePlace F, ∀ t l, boundedLetter m₂ l → ∀ i j,
      w ((letter (encode t l) * U) i j) ≤
        max (w ((2 : F)^B))⁻¹
          ((2 : ℝ)^(jointRate place p H f w) * (w ((t₀.factorial : F)^c))⁻¹)) :
    let Z := fun t u => ((digits t u).map (fun i => letter i * U)).prod
    (∀ v t u i j, ‖algebraMap F (receiveField F p place v) (Z t u i j)‖ ≤ (2 : ℝ)^m) ∧
    (∀ v t u, ‖algebraMap F (receiveField F p place v) (Z t u).trace‖ ≤ (2 : ℝ)^m) ∧
    ∀ v t u (B : Matrix I I (receiveField F p place v)) (R : ℝ), 0 ≤ R →
      (∀ i j, ‖B i j‖ ≤ R) →
      ‖((Z t u).map (algebraMap F (receiveField F p place v)) * B).trace‖ ≤ (2 : ℝ)^m * R := by
  apply letterWord p place m₂ (fun i => letter i * U) encode digits hlen hmem m₁ m hm₁ budget
  intro v t l hl i j
  exact (correctedReceive p place v ((letter (encode t l) * U) i j) B t₀ c
    (jointRate place p H f) H (jointRate_receive place p H f v).le
    (fun w => hf w t l hl i j)).trans hsize

end Q484.Local
