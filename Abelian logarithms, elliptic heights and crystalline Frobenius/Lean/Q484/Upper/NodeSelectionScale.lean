import Q484.Upper.NodeSelections
import Q484.Scales.Paper

namespace Q484.Upper
open Q484.Compression Q484.Scales Filter Asymptotics

theorem nodeSelectionScale {m D : ℕ → ℕ} (h : PaperScale m D)
    (γ : Type) [Fintype γ] (k : ℕ) {c₁ z₁ : ℝ} (hc : 0 < c₁) (hz : 0 < z₁) :
    ∀ᶠ i in atTop,
      let κ₃ := ↥(allSelections (Fin k) (Fin ⌈X (m i)^3⌉₊ × γ))
      (Fintype.card κ₃ : ℝ) ≤ smoothR (m i)^c₁ ∧
      (Fintype.card κ₃ : ℝ) ≤ (2 : ℝ)^(smoothR (m i)^z₁) := by
  let b := ((Fintype.card γ : ℝ) + 1)^k
  have lim (a : ℝ) (ha : 0 < a) :=
    ((h.U_R 1 (k : ℝ) ha).const_mul_left b).bound (by norm_num : (0 : ℝ) < 1)
  have ht : Tendsto (fun i => Real.log (m i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.m_top)
  filter_upwards [lim c₁ hc, lim z₁ hz, ht.eventually (eventually_ge_atTop (Real.log 2)),
    h.m_top.eventually (U_pos 1)] with i h₁ h₂ hlog hu
  intro κ₃
  have hx : 1 ≤ X (m i) := by
    unfold X Real.logb
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
    exact hlog
  have hceil : ⌈X (m i)^3⌉₊ ≤ auxU 1 (m i) :=
    Nat.ceil_mono (pow_le_pow_right₀ hx (by norm_num : 3 ≤ 10*1))
  have hcard : Fintype.card κ₃ ≤ ((Fintype.card γ + 1) * auxU 1 (m i))^k := by
    have h' := selectionCardBound (Fin k) (Fin ⌈X (m i)^3⌉₊ × γ)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h'
    refine h'.trans (Nat.pow_le_pow_left ?_ _)
    rw [add_mul, one_mul, mul_comm (Fintype.card γ)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hceil) hu
  have hb : 0 ≤ b := by unfold b; positivity
  have hr := smoothR_pos (m i)
  have bound : (Fintype.card κ₃ : ℝ) ≤ b * (auxU 1 (m i) : ℝ)^k := by
    unfold b
    rw [← mul_pow]
    exact_mod_cast hcard
  have applyLimit (a : ℝ) (hl : ‖b * (auxU 1 (m i) : ℝ)^(k : ℝ)‖ ≤
      1 * ‖smoothR (m i)^a‖) : (Fintype.card κ₃ : ℝ) ≤ smoothR (m i)^a := by
    rw [one_mul, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hl
    exact bound.trans hl
  refine ⟨applyLimit c₁ h₁, ?_⟩
  have hnat := Nat.lt_two_pow_self (n := Fintype.card κ₃)
  refine le_trans (show (Fintype.card κ₃ : ℝ) ≤ (2 : ℝ)^Fintype.card κ₃ by
    exact_mod_cast hnat.le) ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (applyLimit z₁ h₂)

end Q484.Upper
