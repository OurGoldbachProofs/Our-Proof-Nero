import Q484.PositiveSection.LetterScale
import Q484.PositiveSection.LetterFrequency

namespace Q484.PositiveSection
open Filter Q484.Scales Q484.Readout Matrix

set_option maxHeartbeats 1200000

theorem letterFamily {V : Type} [AddCommGroup V] [Module ℂ V] {n r : ℕ}
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (u : (Fin r → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (l : ℕ)
    {m aux : ℕ → ℕ} (h : PaperScale m aux) {α : ℝ} (ha : 0 ≤ α)
    (g b w c a₂ a₁ d : ℕ) (hb : b ≤ d) (hw : w ≤ d) (hc : b*c ≤ d)
    (h₂ : b*a₂ ≤ d) (h₁ : b*a₁ ≤ d)
    {C₀ C₁ C₂ P Q₀ F : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hP : 0 ≤ P) (hQ : 1 ≤ Q₀) (hF : 1 ≤ F) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let L := precision α (m j) (aux j)
    let M := ⌈L * R ^ ((d+1:ℕ):ℝ)⌉₊
    let eta := (R ^ b)⁻¹
    let W := R ^ w
    ∀ {Y : Type} (D k : ℕ) (i : Fin l) (p : Option (Fin n) → Fin n → Fin l)
      (forms : Y → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
      (freq : Y → Option (Fin n) → Fin n → ℤ) (δ : Y → ℂ) (L₀ : ℝ),
      1 ≤ L₀ → L₀ ≤ F * L →
      (∀ y a v, forms y a (periodMatrix period t *ᵥ v) =
        2 * Real.pi * Complex.I * ∑ k, (freq y a k : ℂ) * v k) →
      (∀ y a k, ‖(freq y a k : ℂ)‖ ≤ L₀) → (∀ y, ‖δ y‖ ≤ L₀) →
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let B₀ := C₂ * (M : ℝ)^g * Real.exp (C₂ * L₀ * (eta ^ c)⁻¹)
    let T := Real.exp (C₀ * L₀ * (eta ^ a₂)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^M
    let mass := fun y => ∑ a, ∑ k,
      ‖(forms y a).comp ((period.trans t).toLinearMap.comp u) (Pi.single k 1)‖
    let bound := fun y => (P * (B₀ * (1 + eta⁻¹) * Q₀^M)) ^ (n+1) * Real.exp (mass y)
    let H₀ := fun y => ((n+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T ^ (n+1) * Real.exp (mass y * W) +
      2 * Real.exp (C₁ * L₀ * (eta ^ a₁)⁻¹) ^ (n+1)
    let A₀ := fun y => Real.exp (2 * ‖δ y‖ + ∑ j,
      ‖characterDirection (forms y) (δ y) i p (Pi.single j 1)‖)
    (∀ y, bound y ≤ Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)) ∧
    (∀ y, 8 * (mass y * W) ≤ (M : ℝ)) ∧
    (∀ y, 8 * (‖δ y‖ * W) ≤ (M : ℝ)) ∧
    (∀ y, 2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ k * W ^ D) +
      (H₀ y * Real.exp (‖δ y‖ * W) + 2 * A₀ y) * (1 / 2 : ℝ) ^ M ≤ (1/2:ℝ)^(M/2)) := by
  obtain ⟨G,hG,hfreq⟩ := letterFrequency period t u l F hF
  filter_upwards [letterScale h ha n g b w c a₂ a₁ d hb hw hc h₂ h₁ hC₀ hC₁ hC₂ hP hQ hG]
    with j hj
  intro R L M eta W Y D k i p forms freq δ L₀ hl₀ hl hper hm hδ bits B₀ T mass bound H₀ A₀
  have hbounds := fun y => hfreq i p (forms y) (freq y) (δ y) L₀ L (hper y) (hδ y) (hm y) hl₀ hl
  have htotal := fun y => hj D k (δ y) L₀ (mass y) _ hl₀ (hbounds y).1 (hbounds y).2.1
    (hbounds y).2.2.1 (hbounds y).2.2.2
  exact ⟨fun y => (htotal y).2.2.2.1, fun y => (htotal y).1, fun y => (htotal y).2.1,
    fun y => (htotal y).2.2.1⟩

end Q484.PositiveSection
