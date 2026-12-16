import Q484.Division.ReceivePadic
import Q484.Division.IntegralNorm
import Q484.Local.GroupDenominator
import Q484.Tensor.UniformWave
import Q484.Smooth.Ideal

namespace Q484.Mixed
open NumberField IsDedekindDomain Q484.Division Q484.Smooth Q484.Tensor

variable {Base F I : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {J : Ideal (𝓞 F)}

theorem receive_denominator (v : ↥(primesOverFinset place (𝓞 F)))
    {x : F} (hx : IdealClears J x) (a : ℕ) (ha : a ≠ 0) (hJ : (a : 𝓞 F) ∈ J) :
    ‖algebraMap F (receiveField F p place v) x‖ ≤ ‖(a : ℚ_[p])‖⁻¹ := by
  obtain ⟨b, hb⟩ := hx _ hJ
  have hi := Division.integral_norm_le_one (algebraMap F (receiveField F p place v)) b
  have he : ‖(a : receiveField F p place v)‖ = ‖(a : ℚ_[p])‖ := by
    simpa only [map_natCast] using norm_algebraMap' (receiveField F p place v) (a : ℚ_[p])
  rw [← hb, map_mul, map_natCast, map_natCast, norm_mul, he] at hi
  have hp : 0 < ‖(a : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr ha)
  rw [← one_div, le_div_iff₀ hp, mul_comm]
  exact hi

variable {m₀ s₀ : ℕ} {y m : ℝ} (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    (hden₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, IdealClears J (Z t u i j))

include hden₀ in
theorem receive_hz0 (a : ℕ) (ha : a ≠ 0) (hJ : (a : 𝓞 F) ∈ J)
    (hm : ‖(a : ℚ_[p])‖⁻¹ ≤ (2 : ℝ)^m) :
    ∀ v (u : waveDomain m₀ s₀ y) i j,
      ‖algebraMap F (receiveField F p place v) (Z u.1.1 u.1.2 i j)‖ ≤ (2 : ℝ)^m := by
  intro v u i j
  exact (receive_denominator p place v (hden₀ _ _ u.2 i j) a ha hJ).trans hm

include hden₀ in
theorem receive_hz0_absNorm (hJ : J ≠ ⊥) (hm : (J.absNorm : ℝ) ≤ (2 : ℝ)^m) :
    ∀ v (u : waveDomain m₀ s₀ y) i j,
      ‖algebraMap F (receiveField F p place v) (Z u.1.1 u.1.2 i j)‖ ≤ (2 : ℝ)^m := by
  have ha : J.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ
  exact receive_hz0 p place Z hden₀ J.absNorm ha (Ideal.absNorm_mem J)
    ((Local.padic_integer_inverse_le p (L := ℚ_[p]) (Nat.pos_of_ne_zero ha)).trans hm)

end Q484.Mixed
