import Q484.Scales.Absorption

namespace Q484.TraceNext
open Q484.Scales Filter

theorem ordinaryLossExplicit {m P C x y z loss R : ℝ} {e : ℕ}
    (hm : 4 ≤ m) (hp : 4 ≤ P) (hp₂ : P ≤ m^2)
    (hc : C * m^e ≤ (2 : ℝ)^(m^2))
    (hr : 2 ≤ R) (hl : loss ≤ P / 2)
    (hx : x ≤ (2 : ℝ)^(-2*P)) (hy : y ≤ C * m^e * (2 : ℝ)^(-2*m^3))
    (hz : z ≤ (2 : ℝ)^(-P*R)) :
    (x + y + z) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-P) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hm₃ : 4 * m^2 ≤ m^3 := by
    rw [pow_succ' m 2]
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hy' : y ≤ (2 : ℝ)^(-2*P) := by
    refine hy.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
    rw [← Real.rpow_add h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hz' : z ≤ (2 : ℝ)^(-2*P) := hz.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ P)]))
  have hsum : x+y+z ≤ (2 : ℝ)^(2 : ℝ) * (2 : ℝ)^(-2*P) := by
    rw [Real.rpow_two]
    linarith only [hx,hy',hz',Real.rpow_pos_of_pos h2 (-2*P)]
  refine (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (2 : ℝ)^loss)).trans ?_
  rw [← Real.rpow_add h2, ← Real.rpow_add h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The ordinary branch of §2.3, before any rank corrections. The second
error allows the polynomial prefactor in the separating direction. -/
theorem ordinaryLoss {M D : ℕ → ℕ} (h : PaperScale M D) (k : ℕ)
    (a E : ℝ) (ha : 0 < a) (e : ℕ) (C : ℝ) :
    ∀ᶠ j in atTop,
      let m := (M j : ℝ)
      let R := smoothR (M j)
      let P := precision a (M j) (D j)
      ∀ (x y z loss : ℝ), loss ≤ m * R^E →
        x ≤ (2 : ℝ)^(-2*P) → y ≤ C * m^e * (2 : ℝ)^(-2*m^3) →
        z ≤ (2 : ℝ)^(-P*R) →
        (x + y + z) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-P) := by
  have ha' : 0 < 2*a := by positivity
  filter_upwards [h.absorb k 2 0 E ha', h.precision_square a 0,
    h.m_top.eventually (eventually_ge_atTop 4), h.threshold ha' 1,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop C),
    h.m_top.eventually (eventually_ge_atTop (e+1))] with j hR hs hm hD hr hC he
  intro m R P x y z loss hl hx hy hz
  have hm' : 4 ≤ m := by unfold m; exact_mod_cast hm
  have hp : 4 ≤ P := hm'.trans (le_mul_of_one_le_right (by linarith : 0 ≤ m) hD)
  simp only [Real.rpow_zero, mul_one] at hs hR
  have hc : C * m^e ≤ (2 : ℝ)^(m^2) := by
    have hb : m ≤ (2 : ℝ)^m := by
      unfold m
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := M j)).le
    calc
      _ ≤ m * m^e := mul_le_mul_of_nonneg_right (show C ≤ m from hC)
        (pow_nonneg (by linarith) _)
      _ = m^(e+1) := (pow_succ' m e).symm
      _ ≤ ((2 : ℝ)^m)^(e+1) := pow_le_pow_left₀ (by linarith) hb _
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), sq m]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact mul_le_mul_of_nonneg_left (by unfold m; exact_mod_cast he) (by linarith)
  refine ordinaryLossExplicit hm' hp hs hc hr ?_ hx hy hz
  change 2 * R^E ≤ (D j : ℝ)^(2*a) at hR
  unfold P precision
  change loss ≤ m * (D j : ℝ)^(2*a) / 2
  linarith only [hl, mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ m)]

end Q484.TraceNext
