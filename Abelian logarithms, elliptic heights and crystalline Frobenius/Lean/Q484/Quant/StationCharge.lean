import Q484.Quant.DiscChargePaper
import Q484.Scales.UpperBudget

namespace Q484.Quant
open Filter Q484.Scales

theorem station_charge {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (c : ℝ) {a θ : ℝ} (ha : 0 < a) (ht : 0 < θ)
    (p : ℕ) [Fact p.Prime] :
    let α := θ*a/2
    ∀ᶠ i in atTop,
      let P := precision ((a+α)/2) (m i) (D i)
      let q := upperQ α (m i) (D i)
      let copies := auxU k (m i) ^ 100
      ∀ {V F : Type} [Field F] (K : V → Type) [∀ v, NormedField (K v)]
        [∀ v, NormedAlgebra ℚ_[p] (K v)] (embed : ∀ v, F →+* K v) (ξ : F)
        (mass : ℝ) (bits : ℕ), 0 ≤ mass → bits+1 ≤ auxU k (m i) →
        let major := (2:ℝ)^(2*mass)
        2*mass ≤ (m i : ℝ) * smoothR (m i)^c →
        (∀ v, ‖embed v ξ‖ ≤ (2 : ℝ)^(P/3)) →
        mass ≤ 10 * P ∧ ∃ charge : V → ℝ,
          (∀ v, ‖embed v ξ‖ * (major^(bits+2) * (major^(bits+2)) ^ copies) ≤ (2 : ℝ) ^ charge v) ∧
          (∀ v, charge v + q ≤ 30 * P) ∧
          (∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖) := by
  intro α
  have ha' : 0 < (a+α)/2 := by unfold α; positivity
  filter_upwards [discPathBits h k c ha',discChargePaper h hk 1 c ha (show 0 < θ/2 by positivity) p,
    h.D_top.eventually (eventually_ge_atTop 1)] with i hpath hh hi
  intro P q copies V F _ K _ _ embed ξ mass bits hmass hbits major hbound hξ
  have hd : 1 ≤ (D i:ℝ) := by exact_mod_cast hi
  have hP : precision ((1 + θ / 2 / 2) * a / 2) (m i) (D i) ≤ P := by
    unfold P α precision
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd
      (by nlinarith [mul_pos ht ha])) (Nat.cast_nonneg _)
  have hu : 1 ≤ auxU k (m i) := by omega
  have hpath' := hpath 0 (one_le_pow₀ hu)
  rw [Nat.cast_zero, zero_add, mul_one] at hpath'
  have hmass' : 2*mass ≤ P := hbound.trans ((le_mul_of_one_le_right ((show 0 ≤ 2*mass by positivity).trans hbound)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans hpath')
  refine ⟨by linarith only [hmass, hmass'],?_⟩
  have hmaj : 1 ≤ major := Real.one_le_rpow (by norm_num) (by positivity)
  have H := hh (bits+1) (D i) P (by simpa using hbits) (Nat.cast_nonneg _) le_rfl hP
    K embed ξ (fun _ => major) (fun _ => hmaj) (fun _ => Real.rpow_le_rpow_of_exponent_le (by norm_num) hbound) hξ
  have he : θ/2*a/2 = α/2 := by unfold α; ring
  simpa only [he, q, upperQ, copies, zero_add, pow_one] using H


theorem station_bit_bound {F K : Type} [Field F] [NormedField K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (σ : F →+* K)
    {bits : ℕ} {mass : ℝ} (hb : (bits:ℝ) ≤ mass) :
    (‖σ (2:F)‖⁻¹)^bits ≤ (2:ℝ)^mass := by
  rw [map_ofNat]
  have hn := discNormTwo p K
  have hi : ‖(2:K)‖⁻¹ ≤ (2:ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : 0 < (2:ℝ)⁻¹) hn
    simpa only [one_div, inv_inv] using h
  refine (pow_le_pow_left₀ (by positivity) hi bits).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
end Q484.Quant




