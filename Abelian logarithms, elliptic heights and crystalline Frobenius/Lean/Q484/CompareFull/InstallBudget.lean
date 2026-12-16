import Q484.Stopping.SelectedRank
import Q484.Stopping.TargetEdgeScale19

namespace Q484.CompareFull
open Q484.Scales Q484.Stopping Filter

theorem principalInstallBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (_hd : 0 < d) (C : ℝ) :
    ∀ᶠ i in atTop,
      let m := seq i
      let R := smoothR m
      let β := Fin ⌈X m ^ 3⌉₊
      8 ≤ R ∧ 2^22*C ≤ R ∧ Fintype.card (Fin k × β) ≤ ⌈R⌉₊^2 ∧
      (2*⌈R⌉₊^19)*(k*m) ≤ m^k ∧
      (Fintype.card (Fin k × β):ℝ) ≤ (auxU k m:ℝ)^(1:ℝ) ∧ 0 < m ∧
      (∀ n : ℕ, n ≤ 2^(auxU k m/2) → (n:ℝ) ≤ (2:ℝ)^((m:ℝ)*R^45)) ∧
      (2:ℝ)^((m:ℝ)*R^45) ≤ (2:ℝ)^((m:ℝ)*R^(46:ℝ)) ∧
      (2:ℝ)^((m:ℝ)*R^46) = (2:ℝ)^((m:ℝ)*R^(46:ℝ)) := by
  have hk' : 0 < k := by omega
  filter_upwards [(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (2^22*C)),
    target_rows scale hk', target_edge_scale19 scale hk,
    scale.m_top.eventually (eventually_ge_atTop 2),
    scale.m_top.eventually (coordinate_half_varying hk' k),
    (scale.U_R k 1 (show (0:ℝ) < 1 by norm_num)).def zero_lt_one]
    with i hx hc hn hedge hm hv hu
  intro m R β
  have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
  have hr8 : 8 ≤ R := hx
  have hr : 1 ≤ R := by linarith
  have hu' : (auxU k m:ℝ) ≤ R := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (smoothR_pos _), one_mul] using hu
  have h46 : R^(46:ℝ) = R^46 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast R 46
  refine ⟨hx, hc, hn, hedge, ?_, hm', ?_, ?_, by rw [h46]⟩
  · have he : k*(1+⌈(X m)^3⌉₊)^k ≤ auxU k m / 2 := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      exact (Nat.pow_le_pow_left hm _).trans hv
    have hl : ⌈(X m)^3⌉₊ ≤ (1+⌈(X m)^3⌉₊)^k :=
      (Nat.le_add_left _ 1).trans (Nat.le_self_pow hk'.ne' _)
    unfold β
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Real.rpow_one]
    exact Nat.cast_le.mpr ((Nat.mul_le_mul_left k hl).trans (he.trans (Nat.div_le_self _ 2)))
  · intro n h
    have h' : (n:ℝ) ≤ (2:ℝ)^(auxU k m/2) := by exact_mod_cast h
    rw [← Real.rpow_natCast] at h'
    refine h'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    exact ((Nat.cast_le.mpr (Nat.div_le_self _ 2)).trans hu').trans
      ((le_self_pow₀ hr (by decide : (45:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hr) _) (by exact_mod_cast hm')))
  · rw [h46]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (Nat.cast_nonneg _))

end Q484.CompareFull
