import Q484.Mixed.ReceiveDenominator
import Q484.AddChange.LetterIdeal
import Q484.Smooth.WordLocal

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Smooth Q484.AddChange Q484.Mixed

variable {Base F T Ξ Y : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {k : ℕ} (m₂ : ℕ) (letter : Ξ → Matrix Y Y F)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)

theorem letterNorm (J : Ideal (𝓞 F))
    (hden : ∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (letter (encode t l) i j))
    (a : ℕ) (ha : a ≠ 0) (hmem : (a : 𝓞 F) ∈ J) (m₁ : ℝ)
    (hm : ‖(a : ℚ_[p])‖⁻¹ ≤ (2 : ℝ)^m₁) :
    ∀ v t l, boundedLetter m₂ l → ∀ i j,
      ‖algebraMap F (receiveField F p place v) (letter (encode t l) i j)‖ ≤ (2 : ℝ)^m₁ :=
  fun v t l hl i j => (receive_denominator p place v (hden t l hl i j) a ha hmem).trans hm

theorem letterNormAbs (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (hden : ∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (letter (encode t l) i j))
    (m₁ : ℝ) (hm : (J.absNorm : ℝ) ≤ (2 : ℝ)^m₁) :
    ∀ v t l, boundedLetter m₂ l → ∀ i j,
      ‖algebraMap F (receiveField F p place v) (letter (encode t l) i j)‖ ≤ (2 : ℝ)^m₁ := by
  have ha := mt Ideal.absNorm_eq_zero_iff.mp hJ
  exact letterNorm p place m₂ letter encode J hden J.absNorm ha (Ideal.absNorm_mem J) m₁
    ((padic_integer_inverse_le p (L := ℚ_[p]) (Nat.pos_of_ne_zero ha)).trans hm)

/-- The product clears every letter. The receiving estimate uses only
the denominator at the source row of the chosen matrix entry. -/
theorem chartLetterNorm {X : Type} [Fintype X] (I : X → Ideal (𝓞 F))
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) (hI : ∀ x, I x ≠ ⊥)
    (source : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Y → X)
    (clear : ∀ t l, boundedLetter m₂ l → ∀ i j,
      IdealClears (letterIdeal (I (source t l i)) bits D a b₀ J) (letter (encode t l) i j))
    (m₁ : ℝ) (hm : ∀ x, ‖((letterIdeal (I x) bits D a b₀ J).absNorm : ℚ_[p])‖⁻¹ ≤
      (2 : ℝ)^m₁) :
    let common := ∏ x, letterIdeal (I x) bits D a b₀ J
    common ≠ ⊥ ∧
    (∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears common (letter (encode t l) i j)) ∧
    ∀ v t l, boundedLetter m₂ l → ∀ i j,
      ‖algebraMap F (receiveField F p place v) (letter (encode t l) i j)‖ ≤ (2 : ℝ)^m₁ := by
  classical
  have hn (x : X) : letterIdeal (I x) bits D a b₀ J ≠ ⊥ :=
    (letterIdeal_bounds (hI x) le_rfl bits D a b₀ J hb).1
  intro common
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun x _ => hn x), ?_, ?_⟩
  · intro t l hl i j r hr
    have hle : common ≤ letterIdeal (I (source t l i)) bits D a b₀ J := by
      unfold common
      rw [← Finset.mul_prod_erase Finset.univ (fun x => letterIdeal (I x) bits D a b₀ J)
        (Finset.mem_univ (source t l i))]
      exact Ideal.mul_le_left
    exact clear t l hl i j r (hle hr)
  · intro v t l hl i j
    exact (receive_denominator p place v (clear t l hl i j) _
      (mt Ideal.absNorm_eq_zero_iff.mp (hn (source t l i))) (Ideal.absNorm_mem _)).trans
      (hm (source t l i))

end Q484.Local

