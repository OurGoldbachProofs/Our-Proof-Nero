import Q484.Scales.Paper

namespace Q484.PositiveSection
open Filter Q484.Scales

variable {m D : ℕ → ℕ}

theorem letterDominates (h : PaperScale m D) (a : ℝ) (d : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop, C * precision a (m i) (D i) * smoothR (m i)^d ≤
      (⌈precision a (m i) (D i) * smoothR (m i)^((d+1 : ℕ) : ℝ)⌉₊ : ℝ) := by
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop C)] with i hi
  change C ≤ smoothR (m i) at hi
  have hr := smoothR_pos (m i)
  have hl : 0 ≤ precision a (m i) (D i) := by unfold precision; positivity
  refine le_trans ?_ (Nat.le_ceil _)
  rw [Real.rpow_natCast, pow_succ]
  calc
    _ ≤ smoothR (m i) * precision a (m i) (D i) * smoothR (m i)^d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hl) (by positivity)
    _ = _ := by ring

theorem letterTop (h : PaperScale m D) {a : ℝ} (ha : 0 ≤ a) (d : ℕ) :
    Tendsto (fun i => ⌈precision a (m i) (D i) * smoothR (m i)^((d+1 : ℕ) : ℝ)⌉₊)
      atTop atTop := by
  apply tendsto_atTop_mono' atTop _ h.m_top
  filter_upwards [h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hd hr
  change 1 ≤ smoothR (m i) at hr
  have hd' : 1 ≤ (D i : ℝ) := by exact_mod_cast hd
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  unfold precision
  exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hd' (by positivity : 0 ≤ 2*a)))
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr (by positivity)))

theorem letterDivDominates (h : PaperScale m D) {a : ℝ} (ha : 0 ≤ a)
    (d K : ℕ) (hk : 0 < K) (C : ℝ) :
    ∀ᶠ i in atTop, C * precision a (m i) (D i) * smoothR (m i)^d ≤
      ((⌈precision a (m i) (D i) * smoothR (m i)^((d+1 : ℕ) : ℝ)⌉₊ / K : ℕ) : ℝ) / 2 := by
  filter_upwards [letterDominates h a d (4 * K * C),
    (letterTop h ha d).eventually (eventually_ge_atTop (2 * K))] with i hi ht
  let M := ⌈precision a (m i) (D i) * smoothR (m i)^((d+1 : ℕ) : ℝ)⌉₊
  change 2 * K ≤ M at ht
  have hq : M ≤ 2 * K * (M / K) := by
    have hmod := Nat.mod_lt M hk
    have he := Nat.mod_add_div M K
    rw [mul_assoc]
    omega
  have hq' : (M : ℝ) ≤ 2 * (K : ℝ) * ((M / K : ℕ) : ℝ) := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 4 * K)
  calc
    _ = 4 * (K : ℝ) * C * precision a (m i) (D i) * smoothR (m i)^d := by ring
    _ ≤ (M : ℝ) := hi
    _ ≤ 2 * (K : ℝ) * ((M / K : ℕ) : ℝ) := hq'
    _ = _ := by unfold M; ring

end Q484.PositiveSection
