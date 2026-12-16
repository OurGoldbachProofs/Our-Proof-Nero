import Q484.Scales.Paper

namespace Q484.Quant
open Q484.Scales Filter

/-- Absorb the support count and the height of a grid point in the
same smooth-radius scale as the coefficient envelope. -/
theorem disc_height_size {m D : ℕ → ℕ} (h : PaperScale m D)
    (r : ℕ) (C : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in atTop, ∀ d : ℕ, ∀ Hc Hp : ℝ,
      (d : ℝ) ≤ m i * smoothR (m i)^C →
      Hc ≤ m i * smoothR (m i)^C → Hp ≤ smoothR (m i)^c →
      Hc + Hp * d + Real.log (((d : ℝ) + 1)^r) ≤
        (m i : ℝ) * smoothR (m i)^(C + c + 1) * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually
      (eventually_ge_atTop (((r : ℝ) + 2) / Real.log 2))] with i h1 hbig
  intro d Hc Hp hd hh hp
  let W := (m i : ℝ) * smoothR (m i)^C
  have hW : 0 ≤ W := (Nat.cast_nonneg d).trans hd
  have hu : W ≤ W * smoothR (m i)^c :=
    le_mul_of_one_le_right hW (Real.one_le_rpow h1 hc)
  have hm : Hp * d ≤ W * smoothR (m i)^c :=
    (mul_le_mul hp hd (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)).trans
      (mul_comm _ _).le
  have hs : Real.log ((d : ℝ) + 1) ≤ W * smoothR (m i)^c :=
    (Real.log_le_sub_one_of_pos (by positivity : 0 < (d : ℝ) + 1)).trans
      (by rw [add_sub_cancel_right]; exact hd.trans hu)
  rw [Real.log_pow, Real.rpow_add (smoothR_pos _), Real.rpow_one,
    Real.rpow_add (smoothR_pos _)]
  calc
    _ ≤ ((r : ℝ) + 2) * (W * smoothR (m i)^c) := by
      linarith only [hh.trans hu, hm, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) r)]
    _ ≤ smoothR (m i) * Real.log 2 * (W * smoothR (m i)^c) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hbig) (hW.trans hu)
    _ = _ := by unfold W; ring

end Q484.Quant
