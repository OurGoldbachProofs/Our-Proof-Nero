import Q484.Scales.Paper
import Q484.Scales.CriterionBudget

namespace Q484.FourierCut
open Filter Q484.Scales

private theorem node_jet_degree {m d k J : ℕ} {R : ℝ}
    (hm : 1 ≤ (m:ℝ)) (hr : 1 ≤ R) (hc : (d:ℝ)+1+2^(k+65) ≤ R)
    (hj : J ≤ m*⌈R⌉₊^(k+65)+1) :
    ((d+J : ℕ):ℝ) ≤ (m:ℝ)*R^(k+66) := by
  have hc' : (⌈R⌉₊:ℝ) ≤ 2*R := by
    linarith only [hr,Nat.ceil_lt_add_one (zero_le_one.trans hr)]
  have hJ : (J:ℝ) ≤ (m:ℝ)*(2*R)^(k+65)+1 := by
    refine (Nat.cast_le.mpr hj).trans ?_
    push_cast
    gcongr
  have h1 := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hr (n := k+65))
  rw [Nat.cast_add, show k+66 = k+65+1 by omega, pow_succ R (k+65), ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (zero_le_one.trans h1))
  rw [mul_pow] at hJ
  linarith only [hJ,le_mul_of_one_le_left (by positivity : 0 ≤ (d:ℝ)+1) h1]

private theorem node_jet_base {m u L d J : ℕ} (e : ℕ)
    (hm : 3 ≤ (m:ℝ)) (hu : m ≤ 2^u) (hl : L ≤ m^2) :
    (2*(m:ℝ)^2+1)^d*(1+(m:ℝ)^e*L)^J ≤ (2:ℝ)^(u*(e+3)*(d+J)) := by
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have h1 : 1 ≤ (m:ℝ)^2 := one_le_pow₀ hm1
  have hb : 2*(m:ℝ)^2+1 ≤ (m:ℝ)^(e+3) := by
    refine le_trans (b := (m:ℝ)^3) ?_ (pow_le_pow_right₀ hm1 (by omega))
    linarith only [h1,mul_le_mul_of_nonneg_right hm (sq_nonneg (m:ℝ))]
  have hl' : (L:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hl
  have hb' : 1+(m:ℝ)^e*L ≤ (m:ℝ)^(e+3) := by
    have hle : (m:ℝ)^e*L ≤ (m:ℝ)^(e+2) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left hl' (by positivity)
    rw [show e+3 = e+2+1 by omega, pow_succ (m:ℝ) (e+2)]
    linarith only [hle, one_le_pow₀ hm1 (n := e+2),
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (m:ℝ)^(e+2))]
  have hu' : (m:ℝ) ≤ (2:ℝ)^u := by exact_mod_cast hu
  calc
    _ ≤ ((m:ℝ)^(e+3))^d*((m:ℝ)^(e+3))^J := by gcongr
    _ = ((m:ℝ)^(e+3))^(d+J) := (pow_add _ _ _).symm
    _ ≤ (((2:ℝ)^u)^(e+3))^(d+J) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]

theorem eventual_node_jet_mass {m D : ℕ → ℕ} (scale : PaperScale m D)
    (e d k : ℕ) {α a : ℝ} (hα : (k:ℝ)+75 ≤ α) (ha : 0 ≤ a) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      ∀ L J : ℕ, L ≤ (m i)^2 → J ≤ m i*⌈R⌉₊^(k+65)+1 →
        (2*(m i:ℝ)^2+1)^d*(1+(m i:ℝ)^e*L)^J ≤ (2:ℝ)^(precision a (m i) (D i)*R^(α+2+3)) := by
  have ht : Tendsto (fun i => (m i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale.m_top
  filter_upwards [ht.eventually (eventually_ge_atTop 3),
    scale.D_top.eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (grid_size (show 0 < 1 by decide) 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((d:ℝ)+1+2^(k+65))),
    (scale.U_R 1 1 (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1/((e:ℝ)+3) by positivity)]
    with i hm hd hg hc hu
  intro R L J hl hj
  have hm' : 3 ≤ (m i:ℝ) := hm
  have hc' : (d:ℝ)+1+2^(k+65) ≤ R := hc
  have hr : 1 ≤ R := by linarith only [hc', Nat.cast_nonneg (α := ℝ) d,
    (by positivity : (0:ℝ) ≤ 2^(k+65))]
  rw [Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (smoothR_pos _)] at hu
  have hu' : (auxU 1 (m i):ℝ)*((e:ℝ)+3) ≤ R := by
    unfold R
    rw [one_div, inv_mul_eq_div] at hu
    exact (le_div_iff₀ (by positivity)).mp hu
  have hp : (m i:ℝ) ≤ precision a (m i) (D i) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow (by exact_mod_cast hd)
      (by positivity))
  rw [pow_one] at hg
  refine (node_jet_base e hm' hg hl (d := d) (J := J)).trans ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  refine (mul_le_mul hu' (node_jet_degree (by linarith only [hm']) hr hc' hj)
    (Nat.cast_nonneg _) (zero_le_one.trans hr)).trans ?_
  rw [mul_left_comm, ← pow_succ', ← Real.rpow_natCast]
  exact mul_le_mul hp (Real.rpow_le_rpow_of_exponent_le hr (by push_cast; linarith))
    (Real.rpow_nonneg (zero_le_one.trans hr) _) ((Nat.cast_nonneg _).trans hp)

end Q484.FourierCut

