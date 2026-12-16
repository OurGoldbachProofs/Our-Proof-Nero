import Q484.FourierCut.JetScale
import Q484.FourierCut.DirectionBudget
import Q484.FourierCut.JetMass
import Q484.FourierCut.LetterMassScale
import Q484.FourierCut.Polynomial

namespace Q484.FourierCut
open Filter Q484.Scales

set_option maxHeartbeats 2500000

theorem orbit_jet_envelope {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α T : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T) (n D₀ d d₀ k b : ℕ) (Q₀ F₀ : ℝ)
    {l : ℕ} (v : Fin l → Fin l → ℂ) (σ : Type) [Fintype σ] :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let P := precision α (m j) (D j)
      let P₀ := precision 0 (m j) (D j)
      let L₀ := F₀ * P₀
      let M := ⌈P₀ * R ^ ((d₀+1:ℕ):ℝ)⌉₊
      let deg := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
      let B := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
      let H := ⌈P₀ * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let q := ⌈P * R ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈P * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      let rho := (R ^ ((b : ℝ) + 1))⁻¹
      ∀ (eta : ℝ) (S : Set (Fin l → ℝ)) (z : (Fin l → ℂ) → σ → ℂ),
        0 < eta → rho ≤ eta → (∀ y ∈ S, ∀ i, eta ≤ y i ∧ y i ≤ 1 - eta) →
        generatorBalls z S eta rho ((2 : ℝ)^⌈R^2⌉₊) →
        0 < L ∧ 0 < ⌊R⌋₊ ∧ L * ⌊R⌋₊ ^ 40 ≤ m j ^ power ∧ L ≤ m j ^ 2 ∧
        ∀ {F : Type} [Field F] (p : MvPolynomial σ F) (ψ : F →+* ℂ)
          (bits J : ℕ) (r : ℝ), J ≤ m j * ⌈R⌉₊ ^ (k+65) → r ≤ L₀ →
          p.totalDegree ≤ deg →
          (∀ (τ : F →+* ℂ) i, ‖τ (p.coeff i)‖ ≤ B * Real.exp r + 2 / (2 : ℝ)^bits) →
          retainedJets S eta L H q J v (conjugatePolynomial ψ p z) := by
  filter_upwards [jet_chart_scale h hα (show 0 ≤ ((d₀+6:ℕ):ℝ) + 1 by positivity)
      hT (show 0 ≤ (b:ℝ)+1 by positivity) hp l 1 k,
    fixed_direction_budget h v, letter_mass_scale h (le_refl (0:ℝ)) n D₀ d d₀ (Fintype.card σ) Q₀ F₀,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1)]
    with j hc hv hmass hR hm hD
  intro R P P₀ L₀ M deg B H s q L rho eta S z he hr hbox hz
  obtain ⟨K,hK,hupper,hpi,hdir⟩ := hv
  have hp' : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hR' : 2 ≤ R := hR
  have hr' : 0 < R := by linarith
  have hlow : P₀ ≤ P := by
    unfold P₀ P precision
    simp only [mul_zero,Real.rpow_zero,mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hb : 1 ≤ P * R ^ ((d₀+6:ℕ):ℝ) :=
    one_le_mul_of_one_le_of_one_le hp' (Real.one_le_rpow (by linarith) (by positivity))
  have hH : (H : ℝ) ≤ P * R ^ s := by
    have hceil : H ≤ ⌈P * R ^ ((d₀+6:ℕ):ℝ)⌉₊ := Nat.ceil_mono (mul_le_mul_of_nonneg_right hlow (by positivity))
    refine (Nat.cast_le.mpr hceil).trans ((Nat.ceil_lt_add_one (zero_le_one.trans hb)).le.trans ?_)
    unfold s
    rw [Real.rpow_add_one hr'.ne', ← mul_assoc]
    nlinarith
  have hh := hc H 0 K eta rho hH (Nat.zero_le _) hK hupper hr le_rfl
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
  intro F inst p ψ bits J r hJ hrL hd hcoeff
  obtain ⟨hl,_,_,_,hcut,cost,hbq,hj⟩ := hc H J K eta rho hH hJ hK hupper hr le_rfl
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hb' : B * Real.exp r + 2 / (2 : ℝ)^bits ≤ B * Real.exp L₀ + 2 :=
    add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrL) hB)
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have hl' := (jet_mass p hd hcoeff ψ).trans (mul_le_mul_of_nonneg_left hb' (by positivity))
  exact polynomial_truncation ψ p z hd (one_le_pow₀ (by norm_num)) hz
    ((mul_le_mul_of_nonneg_right hl' (by positivity)).trans hmass) he
    (show 0 < rho by unfold rho; positivity) he hbox hl hK hcut cost hbq hj v hpi hdir

end Q484.FourierCut

