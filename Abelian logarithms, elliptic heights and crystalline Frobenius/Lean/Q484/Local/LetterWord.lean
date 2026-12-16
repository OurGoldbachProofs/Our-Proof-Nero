import Q484.Criterion.EncodedLocal
import Q484.Division.Receive

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Smooth Q484.Criterion
open scoped NumberField

variable {Base F T Ξ I : Type} [Field Base] [NumberField Base] [Field F]
  [NumberField F] [Algebra Base F] [Fintype I] [DecidableEq I]

theorem letterWord {k : ℕ} (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (m₂ : ℕ) (letter : Ξ → Matrix I I F)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : T → ℤ → List Ξ)
    (hlen : ∀ t u, (digits t u).length ≤ k * (3 * 2^k))
    (hmem : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₂ l ∧ encode t l = a)
    (m₁ m : ℝ) (hm₁ : 0 ≤ m₁) (budget : (k * (3 * 2^k) : ℕ) * m₁ ≤ m)
    (hz : ∀ v t l, boundedLetter m₂ l → ∀ i j,
      ‖algebraMap F (receiveField F p place v) (letter (encode t l) i j)‖ ≤ (2 : ℝ)^m₁) :
    let Z := fun t u => ((digits t u).map letter).prod
    (∀ v t u i j, ‖algebraMap F (receiveField F p place v) (Z t u i j)‖ ≤ (2 : ℝ)^m) ∧
    (∀ v t u, ‖algebraMap F (receiveField F p place v) (Z t u).trace‖ ≤ (2 : ℝ)^m) ∧
    ∀ v t u (B : Matrix I I (receiveField F p place v)) (R : ℝ), 0 ≤ R →
      (∀ i j, ‖B i j‖ ≤ R) →
      ‖((Z t u).map (algebraMap F (receiveField F p place v)) * B).trace‖ ≤ (2 : ℝ)^m * R := by
  intro Z
  have bound (v : ↥(primesOverFinset place (𝓞 F))) :=
    encodedLocal m₂ encode digits letter (algebraMap F (receiveField F p place v))
      (receive_ultra F p place v) m₁ m hm₁ budget hlen hmem (hz v)
  refine ⟨bound, ?_, ?_⟩
  · intro v t u
    rw [Matrix.trace, map_sum]
    exact receiving_sum (receive_ultra F p place v) _ (by positivity)
      (fun i => bound v t u i i)
  · intro v t u B R hR hB
    rw [Matrix.trace]
    apply receiving_sum (receive_ultra F p place v) _ (by positivity)
    intro i
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
    apply receiving_sum (receive_ultra F p place v) _ (by positivity)
    intro j
    rw [norm_mul]
    exact mul_le_mul (bound v t u i j) (hB j i) (norm_nonneg _) (by positivity)

end Q484.Local
