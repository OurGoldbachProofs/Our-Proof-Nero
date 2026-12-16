import Q484.Local.CorrectedLetterWord

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Smooth Q484.Criterion

theorem correctedRateBound (B T c : ℕ) (H m₁ : ℝ)
    (hb : (B : ℝ) ≤ m₁) (hh : H + Real.log ((T.factorial : ℝ)^c) / Real.log 2 ≤ m₁) :
    max ((2 : ℝ)^B) ((2 : ℝ)^H * (T.factorial : ℝ)^c) ≤ (2 : ℝ)^m₁ := by
  have ht : 0 < (T.factorial : ℝ)^c := by positivity
  have htwo : (1 : ℝ) < 2 := by norm_num
  refine max_le ?_ ?_
  · rw [← Real.rpow_natCast (2:ℝ) B]
    exact Real.rpow_le_rpow_of_exponent_le htwo.le hb
  · have hpow : (2 : ℝ)^(Real.log ((T.factorial : ℝ)^c) / Real.log 2) =
        (T.factorial : ℝ)^c := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) htwo.ne' ht
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le htwo.le hh)
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), hpow]

theorem sampledLetterBounds {K F I S T : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (letter : S → Matrix I I F) {k : ℕ}
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → S)
    (m₂ : ℕ) (J : Ideal (𝓞 F)) (C₀ : ℝ) (B width c : ℕ) (H m₁ : ℝ)
    (hb : (B : ℝ) ≤ m₁) (hh : H + Real.log ((width.factorial : ℝ)^c) / Real.log 2 ≤ m₁)
    (hf : ∀ v s i j, ‖algebraMap F (receiveField F p place v) (letter s i j)‖ ≤
      max ((2 : ℝ)^B) ((2 : ℝ)^H * (width.factorial : ℝ)^c))
    (ha : ∀ (τ : F →+* ℂ) s i j, ‖τ (letter s i j)‖ ≤ C₀)
    (hc : ∀ s i j, IdealClears J (letter s i j)) :
    (∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (letter (encode t l) i j)) ∧
    (∀ t l, boundedLetter m₂ l → ∀ τ : F →+* ℂ, ∀ i j, ‖τ (letter (encode t l) i j)‖ ≤ C₀) ∧
    ∀ v t l, boundedLetter m₂ l → ∀ i j,
      ‖algebraMap F (receiveField F p place v) (letter (encode t l) i j)‖ ≤ (2 : ℝ)^m₁ :=
  ⟨fun t l _ => hc (encode t l), fun t l _ τ => ha τ (encode t l),
    fun v t l _ i j => (hf v (encode t l) i j).trans (correctedRateBound B width c H m₁ hb hh)⟩

end Q484.Local
