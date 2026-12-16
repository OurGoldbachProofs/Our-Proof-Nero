import Q484.Quant.DiscChargePaper
import Q484.Scales.UpperBudget

namespace Q484.Quant
open Filter Q484.Scales

theorem selected_charge {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (c : ℝ) {a θ : ℝ} (ha : 0 < a) (ht : 0 < θ)
    (p : ℕ) [Fact p.Prime] :
    let α := θ*a/2
    ∀ᶠ i in atTop,
      let P := precision ((a+α)/2) (m i) (D i)
      let q := upperQ α (m i) (D i)
      let copies := auxU k (m i) ^ 100
      ∀ {V F : Type} [Field F] (K : V → Type) [∀ v, NormedField (K v)]
        [∀ v, NormedAlgebra ℚ_[p] (K v)] (embed : ∀ v, F →+* K v) (ξ : F)
        (major : ℝ), 1 ≤ major →
        major ≤ (2 : ℝ) ^ ((m i : ℝ) * smoothR (m i)^c) →
        (∀ v, ‖embed v ξ‖ ≤ (2 : ℝ)^(P/3)) →
        ∃ charge : V → ℝ,
          (∀ v, ‖embed v ξ‖ * (major * major ^ copies) ≤ (2 : ℝ) ^ charge v) ∧
          (∀ v, charge v + q ≤ 30 * P) ∧
          (∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖) := by
  intro α
  filter_upwards [discChargePaper h hk 0 c ha (show 0 < θ/2 by positivity) p,
    h.D_top.eventually (eventually_ge_atTop 1)] with i hh hi
  intro P q copies V F _ K _ _ embed ξ major hmaj hbound hξ
  have hd : 1 ≤ (D i:ℝ) := by exact_mod_cast hi
  have hP : precision ((1 + θ / 2 / 2) * a / 2) (m i) (D i) ≤ P := by
    unfold P α precision
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd
      (by nlinarith [mul_pos ht ha])) (Nat.cast_nonneg _)
  have H := hh 0 (D i) P (Nat.zero_le _) (Nat.cast_nonneg _) le_rfl hP
    K embed ξ (fun _ => major) (fun _ => hmaj) (fun _ => hbound) hξ
  have he : θ/2*a/2 = α/2 := by unfold α; ring
  simpa only [he, q, upperQ, copies, zero_add, pow_one] using H

end Q484.Quant
