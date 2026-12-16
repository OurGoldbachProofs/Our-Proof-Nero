import Q484.PositiveSection.RegisterPhysicalInput
import Q484.PositiveSection.LetterRates
import Q484.PositiveSection.VariableRank
import Q484.PositiveSection.VariableRound
import Q484.MovingCompare.RightSplit

namespace Q484.PositiveSection
open Q484.Scales Q484.Smooth Q484.MovingCompare Q484.Division Q484.Local NumberField Filter
open scoped NumberField
set_option maxHeartbeats 900000

theorem variablePhysical {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (k d₀ cc : ℕ) (E : ℝ) (hd₀ : 2 ≤ d₀)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] :
    ∀ᶠ i in atTop,
    let m₂ := seq i
    let R := smoothR m₂
    let δ := (1/2:ℝ)^(⌈precision 0 m₂ (deg i) * R^((d₀+1:ℕ):ℝ)⌉₊ / 8)
    let C := (d₀:ℝ)-1
    let T := (d₀:ℝ)+1/2
    ∀ {F X I Ξ : Type} [Field F] [NumberField F] [Algebra Base F]
      [Fintype X] [DecidableEq X] (τ : F →+* ℂ)
      (A : Ξ → Matrix X X F)
      (encode : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
      (ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ)
      (corr : Matrix X X F),
    physicalOutput X I k F m₂ d₀ R δ τ (fun t l => A (encode t l)) ideal →
    ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)) →
    letterRates p place ((m₂:ℝ)*R^E) (fun i => A i * corr) →
    let letter := fun i => A i * corr
    ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ (m₂:ℝ)*R^E ∧
      (∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (letter (encode t l) i j)) ∧
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C₀ ≤ (2:ℝ)^((m₂:ℝ)*R^E) ∧
      (∀ t l, boundedLetter m₂ l → ∀ σ : F →+* ℂ, ∀ i j, ‖σ (letter (encode t l) i j)‖ ≤ C₀) ∧
    ∃ (rr : ℕ) (B₁ δ₁ : ℝ), 1 ≤ B₁ ∧ 0 ≤ δ₁ ∧
      B₁ ≤ (2:ℝ)^((m₂:ℝ)*R^C) ∧ δ₁ ≤ (2:ℝ)^(-(m₂:ℝ)*R^T) ∧
      (rr:ℝ)/Fintype.card X ≤ (R^18)⁻¹ ∧
      (∀ t l, boundedLetter m₂ l → ∀ i j, ‖ideal t l i j‖ ≤ B₁) ∧
      ∀ t l, boundedLetter m₂ l → ∃ L E' : Matrix X X ℂ,
        (letter (encode t l)).map τ = ideal t l + L + E' ∧
          L.rank ≤ rr ∧ ∀ i j, ‖E' i j‖ ≤ δ₁ := by
  have top := smooth_top.comp scale.m_top
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    top.eventually (eventually_ge_atTop 256),
    top.eventually (eventually_ge_atTop (8*(cc:ℝ)))] with i hm hr hc
  intro m₂ R δ C T F X I Ξ _ _ _ _ _ τ A encode ideal corr hphys hcorr rates letter
  obtain ⟨B,hB,hbase,hP,r,hrank,hw⟩ := hphys
  obtain ⟨_,hall,J,hJ,hcost,hden⟩ := rates
  have hR : 256 ≤ R := hr
  have hR₀ : 0 ≤ R := by linarith
  have hW : 0 ≤ (m₂:ℝ)*R^E := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hR₀ _)
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨J,hJ,hcost.trans (mul_le_of_le_one_right hW hlog),
    fun t l _ => hden (encode t l), (2:ℝ)^((m₂:ℝ)*R^E),by positivity,le_rfl,
    fun t l _ σ => hall σ (encode t l),r+(1-corr).rank,B,δ,hB,by unfold δ; positivity,
    ?_,?_,variableRank _ _ _ cc R (by linarith) hc hrank hcorr,hP,?_⟩
  · have hc' : C = ((d₀-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d₀), Nat.cast_one]
    rw [hc', Real.rpow_natCast]
    exact (le_add_of_nonneg_right zero_le_one).trans hbase
  · unfold δ T
    simp only [precision, mul_zero, Real.rpow_zero, mul_one]
    exact variableRound m₂ d₀ R hm hR
  · intro t l hl
    obtain ⟨L,ε,hL,hr',he⟩ := hw t l hl
    obtain ⟨L',hL',hr''⟩ := right_split_one_sub (A (encode t l)) corr τ hL le_rfl
    exact ⟨L',ε,hL',hr''.trans (Nat.add_le_add_right hr' _),he⟩

#print axioms variablePhysical
end Q484.PositiveSection
