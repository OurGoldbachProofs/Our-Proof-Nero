import Q484.Local.LetterNorm
import Q484.Local.LetterWord

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Smooth Q484.AddChange Q484.Mixed

variable {Base F T Ξ Y : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {k : ℕ} (m₂ : ℕ) (letter : Ξ → Matrix Y Y F)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)

theorem chartWord [Fintype Y] [DecidableEq Y] {X : Type} (I : X → Ideal (𝓞 F))
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) (hI : ∀ x, I x ≠ ⊥)
    (source : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Y → X)
    (clear : ∀ t l, boundedLetter m₂ l → ∀ i j,
      IdealClears (letterIdeal (I (source t l i)) bits D a b₀ J) (letter (encode t l) i j))
    (m₁ : ℝ) (hm : ∀ x, ‖((letterIdeal (I x) bits D a b₀ J).absNorm : ℚ_[p])‖⁻¹ ≤
      (2 : ℝ)^m₁)
    (digits : T → ℤ → List Ξ)
    (hlen : ∀ t u, (digits t u).length ≤ k * (3 * 2^k))
    (hmem : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₂ l ∧ encode t l = a)
    (m : ℝ) (hm₁ : 0 ≤ m₁) (budget : (k * (3 * 2^k) : ℕ) * m₁ ≤ m) :
    let Z := fun t u => ((digits t u).map letter).prod
    (∀ v t u i j, ‖algebraMap F (receiveField F p place v) (Z t u i j)‖ ≤ (2 : ℝ)^m) ∧
    (∀ v t u, ‖algebraMap F (receiveField F p place v) (Z t u).trace‖ ≤ (2 : ℝ)^m) ∧
    ∀ v t u (B : Matrix Y Y (receiveField F p place v)) (R : ℝ), 0 ≤ R →
      (∀ i j, ‖B i j‖ ≤ R) →
      ‖((Z t u).map (algebraMap F (receiveField F p place v)) * B).trace‖ ≤ (2 : ℝ)^m * R := by
  have hn (x : X) : letterIdeal (I x) bits D a b₀ J ≠ ⊥ :=
    (letterIdeal_bounds (hI x) le_rfl bits D a b₀ J hb).1
  apply letterWord p place m₂ letter encode digits hlen hmem m₁ m hm₁ budget
  intro v t l hl i j
  exact (receive_denominator p place v (clear t l hl i j) _
    (mt Ideal.absNorm_eq_zero_iff.mp (hn (source t l i))) (Ideal.absNorm_mem _)).trans
    (hm (source t l i))

end Q484.Local
