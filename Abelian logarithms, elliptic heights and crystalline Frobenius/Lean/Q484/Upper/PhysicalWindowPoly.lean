import Q484.Upper.PhysicalWindow

namespace Q484.Upper
open Filter Q484.Scales

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

theorem physicalWindowPoly {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) {C E : ℝ} (hC : 0 ≤ C) (hE : 2 ≤ E) :
    ∀ᶠ i in atTop, PhysicalWindow (auxU k (m i)) (m i) (D i) a
      ((m i:ℝ)*smoothR (m i)^C) ((m i:ℝ)^E) := by
  filter_upwards [h.physical_limit hk, h.precision_square a 0, h.precision_square 0 (C+1),
    h.threshold (show 0 < a/2 by positivity) 12, h.m_top.eventually (eventually_ge_atTop 1024),
    h.D_top.eventually (eventually_gt_atTop 0), node_numbers h hk ha C, h.physical_height hk hC,
    h.m_top.eventually (grid_size hk (⌈E⌉₊ * 20))] with i hi hP hR h12 hm hd nums height hgrid
  let U := auxU k (m i)
  let W := (m i:ℝ)*smoothR (m i)^C
  let W₁ := (m i:ℝ)^E
  let M := (m i)^⌈E⌉₊
  have hw : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  have hmi : (1:ℝ) ≤ (m i:ℝ) := by exact_mod_cast (show 1 ≤ m i by omega)
  have hsq : (m i:ℝ)^2 ≤ W₁ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hmi (by norm_num; exact hE)
  have hR' : (m i:ℝ)*smoothR (m i)^(C+1) ≤ (m i:ℝ)^2 := by simpa [precision] using hR
  obtain ⟨hheight,hww⟩ := height _ hw le_rfl
  have hle := hww.trans (hR'.trans hsq)
  refine ⟨nums,hheight.trans (hR'.trans hsq),hle,?_⟩
  intro s hs t N L₀ J₁ J₂ P K W₀ b₀ L
  obtain ⟨hu, hsize, _⟩ := hi
  have he : 1 ≤ ⌈E⌉₊ := by
    have hh : (1:ℝ) ≤ (⌈E⌉₊:ℝ) := le_trans (by linarith) (Nat.le_ceil E)
    exact_mod_cast hh
  have hmM : m i ≤ M := by simpa [M] using Nat.pow_le_pow_right (by omega : 0 < m i) he
  have hexp : M^20 ≤ 2^U := by simpa only [M,U,pow_mul] using hgrid
  have hp : 0 ≤ P := by unfold P precision; positivity
  have hp' : P ≤ (m i:ℝ)^2 := by simpa [P] using hP
  have hw' : W₁ ≤ (M:ℝ)^2 := by
    have h₀ : W₁ ≤ (M:ℝ) := by
      unfold M
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hmi (Nat.le_ceil E)
    exact h₀.trans (by nlinarith [show (1:ℝ) ≤ M by exact_mod_cast (show 1 ≤ M by omega)])
  obtain ⟨hkw, hkP, hBW, hK, hW₀⟩ :=
    physical_round (hm.trans hmM) hp (hp'.trans (hsq.trans hw')) hw hle hw'
  have hb := physical_base_bound hu hs (hsize.trans hmM) hK hW₀
  have hL := physical_length_bound hu hs (hsize.trans hmM) hb hK
  have hU : 0 < U := lt_of_lt_of_le (by decide : 0 < 1024) hu
  have hUN : U ≤ N := by simpa [N] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 2)
  obtain ⟨ht, hs', hN⟩ := physical_width hu hs
  refine ⟨hL.trans (hexp.trans (Nat.pow_le_pow_right (by decide) hUN)), by simp [N],
    hkw, hkP, le_rfl, hBW, ht, hs', hN, le_rfl, ?_⟩
  have hQ : (m i:ℝ) ≤ (upperQ a (m i) (D i):ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ (D i:ℝ)^(a/2))).trans
      (upperQ_bounds (by omega) hd h12).1
  exact (Nat.le_div_iff_mul_le (show 0 < 4*U^102 by positivity)).mpr
    ((physical_cut hu hs hsize).trans (Nat.cast_le.mp hQ))

end Q484.Upper

