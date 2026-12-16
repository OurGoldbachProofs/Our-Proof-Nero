import Q484.FourierCut.GridMargin

namespace Q484.ChartFull
open Filter Q484.Scales Q484.FourierCut

private theorem width_cap {N W : ℕ} {η : ℝ}
    (hw : 2 ≤ (W : ℝ)) (hm : 1 / (N : ℝ) ≤ 8 * η) (hn : 0 < N)
    (he : 8 * η ≤ ((W : ℝ) ^ (41 : ℕ))⁻¹) :
    ∃ Z : ℕ, (η + 3 * η) * N ≤ Z ∧ Z * W ^ 40 ≤ N := by
  have hp : 0 < (W : ℝ) := by linarith
  have ht := (div_le_iff₀ (by positivity : 0 < (N : ℝ))).mp hm
  have hη : 0 ≤ η := by linarith [show 0 ≤ 1 / (N : ℝ) by positivity]
  refine ⟨⌈(η + 3 * η) * N⌉₊, Nat.le_ceil _, ?_⟩
  have hz := Nat.ceil_lt_add_one (by positivity : 0 ≤ (η + 3 * η) * N)
  have hu : (⌈(η + 3 * η) * N⌉₊ : ℝ) ≤ 8 * η * N * W := by
    have h := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 8 * η * N)
    linarith
  have hq := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (W : ℝ)^40)
  have hh : 8 * η * (W : ℝ)^41 ≤ 1 := by
    rw [← one_div] at he
    exact (le_div_iff₀ (by positivity)).mp he
  have hfinal : (⌈(η + 3 * η) * N⌉₊ : ℝ) * (W : ℝ)^40 ≤ N := by
    refine hq.trans ?_
    rw [show 8 * η * (N : ℝ) * W * (W : ℝ)^40 = 8 * η * (W : ℝ)^41 * N by ring]
    simpa using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)
  exact_mod_cast hfinal

theorem grid_power_margin {m D : ℕ → ℕ} (h : PaperScale m D) (d p k A : ℕ)
    (hk : 0 < k) (c T : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ i in atTop, ∃ W Z : ℕ,
      let N := m i ^ k
      let R := ⌊smoothR (m i)⌋₊
      let margin := 8 * (smoothR (m i)^b)⁻¹
      0 < N ∧ 1 ≤ (W : ℝ) ∧ T ≤ W ∧ 8 * margin ≤ ((W : ℝ) ^ c)⁻¹ ∧
      1 / (N : ℝ) ≤ 8 * margin ∧ 0 < margin ∧ margin ≤ 1 ∧
      (margin + 3 * margin) * N ≤ Z ∧ Z * W ^ 40 ≤ N ∧
      (2 * d + p) * (R ^ (A+1)) ^ 40 ≤ W ^ 40 := by
  let L := A + 1
  have hL : L ≠ 0 := Nat.succ_ne_zero _
  let C := (L : ℝ) * max c 41
  have hC : 0 < C := by unfold C L; positivity
  filter_upwards [grid_margin h d p k hk C (max T 2) hC] with b hb
  filter_upwards [hb] with i hi
  obtain ⟨W,_,hn,hw,ht,he,hm,hη,hle,_,_,_,hs⟩ := hi
  have hw' : (W : ℝ) ≤ ↑(W^L) := by exact_mod_cast Nat.le_self_pow hL W
  have h2 : 2 ≤ (↑(W^L) : ℝ) := (le_max_right T 2).trans (ht.trans hw')
  have small (x : ℝ) (hx : x ≤ max c 41) :
      8 * (8 * (smoothR (m i)^b)⁻¹) ≤ ((↑(W^L) : ℝ)^x)⁻¹ := by
    refine he.trans ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg W)]
    rw [← one_div, ← one_div ((W : ℝ) ^ ((L : ℝ) * x))]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hw (mul_le_mul_of_nonneg_left hx (by positivity)))
  have h41 := small 41 (le_max_right _ _)
  rw [show (41 : ℝ) = ((41 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h41
  obtain ⟨Z,hz,hcap⟩ := width_cap h2 hm hn h41
  refine ⟨W^L,Z,hn,hw.trans hw',(le_max_left _ _).trans (ht.trans hw'),
    small c (le_max_left _ _),hm,hη,hle,hz,hcap,?_⟩
  have hh := Nat.pow_le_pow_left hs L
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 40 L, pow_mul _ L 40, pow_mul _ L 40] at hh
  exact (Nat.mul_le_mul_right _ (Nat.le_self_pow hL _)).trans hh

end Q484.ChartFull

