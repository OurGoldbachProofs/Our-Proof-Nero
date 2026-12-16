import Q484.PositiveSection.LetterError
import Q484.PositiveSection.LetterDominates
import Q484.PositiveSection.LetterPowers
import Q484.PositiveSection.LetterBits
import Q484.PositiveSection.LetterThreshold
import Q484.PositiveSection.LetterSize

namespace Q484.PositiveSection
open Filter Q484.Scales

set_option maxHeartbeats 1200000

theorem letterScale {m aux : ℕ → ℕ} (h : PaperScale m aux) {α : ℝ} (ha : 0 ≤ α)
    (n g b w c a₂ a₁ d : ℕ) (hb : b ≤ d) (hw : w ≤ d) (hc : b*c ≤ d)
    (h₂ : b*a₂ ≤ d) (h₁ : b*a₁ ≤ d)
    {C₀ C₁ C₂ P Q₀ F : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hP : 0 ≤ P) (hQ : 1 ≤ Q₀) (hF : 1 ≤ F) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let L := precision α (m j) (aux j)
    let M := ⌈L * R ^ ((d+1:ℕ):ℝ)⌉₊
    let eta := (R ^ b)⁻¹
    let W := R ^ w
    ∀ (D k : ℕ) (δ : ℂ) (L₀ mass z : ℝ), 1 ≤ L₀ → L₀ ≤ F * L →
      mass ≤ F * L → ‖δ‖ ≤ F * L → z ≤ F * L →
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let B₀ := C₂ * (M : ℝ)^g * Real.exp (C₂ * L₀ * (eta ^ c)⁻¹)
    let T := Real.exp (C₀ * L₀ * (eta ^ a₂)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^M
    let B := (P * (B₀ * (1 + eta⁻¹) * Q₀^M)) ^ (n+1) * Real.exp mass
    let H₀ := ((n+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T ^ (n+1) * Real.exp (mass * W) +
      2 * Real.exp (C₁ * L₀ * (eta ^ a₁)⁻¹) ^ (n+1)
    8 * (mass * W) ≤ (M : ℝ) ∧
    8 * (‖δ‖ * W) ≤ (M : ℝ) ∧
    2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ k * W ^ D) +
      (H₀ * Real.exp (‖δ‖ * W) + 2 * Real.exp z) * (1 / 2 : ℝ) ^ M ≤ (1/2:ℝ)^(M/2) ∧
    B ≤ Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M) ∧
    B * Real.exp ‖δ‖ ≤ Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M) := by
  let K := 64 * (n+1+4)
  have hk : 0 < K := by unfold K; omega
  let C := F + C₀ * F + C₁ * F + C₂ * F + C₂ + P + ((n+1:ℕ):ℝ)
  have hF0 : 0 ≤ F := zero_le_one.trans hF
  have hCF : F ≤ C := by
    unfold C
    linarith [mul_nonneg hC₀ hF0, mul_nonneg hC₁ hF0,
      mul_nonneg hC₂.le hF0, Nat.cast_nonneg (α := ℝ) (n+1)]
  have hC := hF.trans hCF
  filter_upwards [letterDivDominates h ha d K hk C,
    (letterTop h ha d).eventually (letterPowers g K hk),
    (letterTop h ha d).eventually (eventually_ge_atTop K),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1)]
    with j hu hg hM hR hm haux
  intro R L M eta W D k δ L₀ mass z hL₀ hL₀' hmass hδ hz bits B₀ T B H₀
  change 1 ≤ R at hR
  have hR0 := zero_lt_one.trans_le hR
  have hL : 1 ≤ L := by
    have hm' : (1:ℝ) ≤ m j := by exact_mod_cast hm
    have hx : (1:ℝ) ≤ aux j := by exact_mod_cast haux
    exact one_le_mul_of_one_le_of_one_le hm' (Real.one_le_rpow hx (by positivity : 0 ≤ 2*α))
  let t := M / K
  change C * L * R^d ≤ (t:ℝ)/2 at hu
  change (M:ℝ)^g ≤ 2^t at hg
  have hCL := le_mul_of_one_le_right (zero_le_one.trans hC) hL
  have hFL := mul_le_mul_of_nonneg_right hCF (zero_le_one.trans hL)
  have hsmall {x : ℝ} (hx : x ≤ C * L) : x ≤ (t:ℝ)/2 := by
    simpa using letterScalar hR hL hC hu hx (Nat.zero_le d)
  have hconst {x : ℝ} (hx : x ≤ C) : x ≤ (2:ℝ)^t :=
    (hsmall (hx.trans hCL)).trans (letterTwo t)
  have hC2 : C₂ ≤ C := by
    unfold C
    linarith [mul_nonneg hC₀ hF0, mul_nonneg hC₁ hF0, mul_nonneg hC₂.le hF0,
      Nat.cast_nonneg (α := ℝ) (n+1)]
  have hprod {x : ℝ} (hx : 0 ≤ x) (hx' : x * F ≤ C) {u : ℕ} (hu' : b*u ≤ d) :
      x * L₀ * (eta ^ u)⁻¹ ≤ (t:ℝ)/2 := by
    have hv : x * L₀ ≤ C * L := by
      refine (mul_le_mul_of_nonneg_left hL₀' hx).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hx' (zero_le_one.trans hL)
    unfold eta
    rw [inv_pow, inv_inv, ← pow_mul]
    exact letterScalar hR hL hC hu hv hu'
  have hsum : C₀ * F + C₁ * F + C₂ * F + P + ((n+1:ℕ):ℝ) ≤ C := by unfold C; linarith
  have hp0 := mul_nonneg hC₀ hF0
  have hp1 := mul_nonneg hC₁ hF0
  have hp2 := mul_nonneg hC₂.le hF0
  have hn := Nat.cast_nonneg (α := ℝ) (n+1)
  have he : 0 < eta := by unfold eta; positivity
  have he1 : eta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  have hi : eta⁻¹ ≤ (2:ℝ)^t := by
    unfold eta
    rw [inv_inv]
    simpa using (letterScalar hR hL hC hu (hC.trans hCL) hb).trans (letterTwo t)
  have hB : B₀ * eta⁻¹ ≤ (2:ℝ)^(4*t) :=
    letterBzero_le M g t C₂ L₀ eta c hC₂ (zero_lt_one.trans_le hL₀) he (hconst hC2) hg
      (hprod hC₂.le (by linarith) hc) hi
  have hB0 : 0 ≤ B₀ := by unfold B₀; positivity
  have hs : 8 * (2 + (4*t+1)*(n+1+3)) ≤ M := (letterThreshold (n+1) M hM).2
  obtain ⟨h₁',h₂',h₃'⟩ := letterError (n+1) M t D k _ δ W mass B₀ eta _ _ z hs
    (hconst (by linarith)) (mul_nonneg hB0 (by positivity)) hB
    (hprod hC₀ (by linarith) h₂) (hprod hC₁ (by linarith) h₁) (hsmall (hz.trans hFL))
    (letterScalar hR hL hC hu (hmass.trans hFL) hw)
    (letterScalar hR hL hC hu (hδ.trans hFL) hw) (letterBits hR D k w)
  refine ⟨h₁', h₂', h₃', ?_⟩
  have hs' : 8 * (4*t+1) ≤ M := by nlinarith
  obtain ⟨hb₀,heta⟩ := letterSize_inputs he he1 hB hi hs'
  have htM : (t:ℝ)/2 ≤ M := by
    have : (t:ℝ) ≤ M := by exact_mod_cast (show t ≤ M by omega)
    linarith
  have hfinal := letterSize n hB0 he hP hQ hb₀ heta
    (((hsmall ((show P ≤ C by linarith).trans hCL)).trans htM).trans
      (by linarith [Real.add_one_le_exp (M:ℝ)]))
    ((hsmall (hmass.trans hFL)).trans htM) ((hsmall (hδ.trans hFL)).trans htM)

  have hQ0 := zero_le_one.trans hQ
  have hBpos : 0 ≤ B := by unfold B; positivity
  exact ⟨(le_mul_of_one_le_right hBpos (Real.one_le_exp (norm_nonneg δ))).trans hfinal, hfinal⟩

end Q484.PositiveSection


