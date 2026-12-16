import Q484.Quant.SmallDisc
import Q484.Scales.Paper

namespace Q484.Quant
open Q484.Scales Filter

theorem disc_error_point {p r b c d : ℝ} (hp : 0 ≤ p) (hr : 8 ≤ r)
    (hc : 0 ≤ c) (hd : b+c+3 < d) :
    discTraceError p r b c d ≤ (2:ℝ) ^ (1 - p * r ^ b / 2) := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have inc (s : ℝ) : 8 * (p * r ^ s) ≤ p * r ^ (s+1) := by
    rw [Real.rpow_add hr0, Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ p * r ^ s)]
  have h1 := inc (b-1)
  rw [sub_add_cancel] at h1
  have h2 := inc (b+c+2)
  have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1
    (show b+c+2+1 ≤ d by linarith)) hp
  have h4 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1
    (show b ≤ b+c+2 by linarith)) hp
  have h5 : 0 ≤ p * r ^ b := by positivity
  unfold discTraceError
  conv_rhs => rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, two_mul]
  apply add_le_add <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num) <;>
    linarith only [h1,h2,h3,h4,h5]

theorem disc_grid_card {ι V : Type} [Fintype ι] [DecidableEq ι] (places : Finset V)
    {N m E L w : ℕ} (hm : 1 ≤ m) (hv : places.card ≤ m ^ E)
    (hn : N ≤ m ^ L) (hw : Fintype.card ι ≤ w) :
    (places.card : ℝ) * (Fintype.card (ι → Fin N) : ℝ) ≤
      (2:ℝ) ^ ((m:ℝ) * ((E+L*w : ℕ) : ℝ)) := by
  rw [Fintype.card_fun, Fintype.card_fin, ← Nat.cast_mul m (E+L*w), Real.rpow_natCast]
  have h : places.card * N ^ Fintype.card ι ≤ 2 ^ (m * (E + L*w)) := by
    calc
      _ ≤ m ^ E * (m ^ L) ^ w :=
        Nat.mul_le_mul hv ((Nat.pow_le_pow_left hn _).trans
          (Nat.pow_le_pow_right (one_le_pow₀ hm) hw))
      _ = m ^ (E + L*w) := by rw [pow_add, pow_mul]
      _ ≤ (2 ^ m) ^ (E + L*w) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
      _ = _ := (pow_mul _ _ _).symm
  exact_mod_cast h

theorem disc_error_sum {m D : ℕ → ℕ} (h : PaperScale m D) (k E L w : ℕ)
    {b c d : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hd : b+c+3 < d) :
    ∀ᶠ n in atTop, ∀ p : ℝ, (m n : ℝ) ≤ p →
      ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] (places : Finset V) (N : ℕ),
      places.card ≤ m n ^ E → N ≤ m n ^ L → Fintype.card ι ≤ w →
      (∑ _v ∈ places, ∑ _i : ι → Fin N, discTraceError p (smoothR (m n)) b c d) ≤
        (2:ℝ) ^ (-((auxU k (m n):ℝ)^390)) := by
  have hr := smooth_top.comp h.m_top
  have hu := ((h.U_R k 390 one_pos).trans
    ((h.R_D 1 one_pos).trans (h.D_m 1 one_pos))).bound one_pos
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    hr.eventually (eventually_ge_atTop 8), hu,
    ((tendsto_rpow_atTop hb).comp hr).eventually
      (eventually_ge_atTop (2 * (((E+L*w : ℕ) : ℝ) + 2)))] with n hm hR hU hg
  intro p hp ι V _ _ places N hv hn hw
  have hm1 : 1 ≤ (m n:ℝ) := by exact_mod_cast hm
  have hp0 : 0 ≤ p := by linarith
  have hpos := smoothR_pos (m n)
  change 8 ≤ smoothR (m n) at hR
  change 2 * (((E+L*w : ℕ) : ℝ) + 2) ≤ smoothR (m n) ^ b at hg
  have hu' : (auxU k (m n):ℝ)^390 ≤ (m n:ℝ) := by
    change ‖(auxU k (m n):ℝ) ^ (390:ℝ)‖ ≤ 1 * ‖(m n:ℝ) ^ (1:ℝ)‖ at hU
    rw [one_mul, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m n)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m n))) _)] at hU
    rw [← Real.rpow_natCast, show ((390:ℕ):ℝ) = 390 by norm_num]
    exact hU
  have hcost := mul_le_mul hp hg (by positivity) hp0
  have ha := disc_grid_card (ι := ι) places hm hv hn hw
  have he := disc_error_point hp0 hR hc hd
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul ha he (by unfold discTraceError; positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [hu',hm1,hcost]

theorem disc_error_herr {m D : ℕ → ℕ} (h : PaperScale m D) (k E L w : ℕ) (hk : 0 < k)
    {b c d : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hd : b+c+3 < d) :
    ∀ᶠ n in atTop, ∀ p : ℝ, (m n : ℝ) ≤ p →
      ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] (places : Finset V) (N : ℕ),
      places.card ≤ m n ^ E → N ≤ m n ^ L → Fintype.card ι ≤ w →
      ∀ a₀ b₀ tol : ℝ, a₀ ≤ (2:ℝ) ^ (-((auxU k (m n):ℝ)^390)) →
      b₀ ≤ (2:ℝ) ^ (-((auxU k (m n):ℝ)^390)) →
      (2:ℝ) ^ (-((auxU k (m n):ℝ)^380)) ≤ tol →
      a₀ + (∑ _v ∈ places, ∑ _i : ι → Fin N, discTraceError p (smoothR (m n)) b c d) +
        b₀ ≤ tol := by
  filter_upwards [disc_error_sum h k E L w hb hc hd,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 4)] with n hs hu
  intro p hp ι V _ _ places N hv hn hw a₀ b₀ tol ha hb' ht
  let U := (auxU k (m n) : ℝ)
  have h4 : (4:ℝ) ≤ U := by unfold U; exact_mod_cast (show 4 ≤ auxU k (m n) from hu)
  have h1 : 1 ≤ U := by linarith
  have hgap : 2 + -(U^390) ≤ -(U^380) := by
    have hm := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ U^380)
    have he := pow_le_pow_right₀ h1 (show 381 ≤ 390 by decide)
    rw [pow_succ] at he
    linarith only [hm,he,one_le_pow₀ h1 (n := 380)]
  have hsum := hs p hp ι V places N hv hn hw
  apply le_trans _ ht
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hgap)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_two]
  unfold U
  linarith only [ha,hb',hsum,Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2)
    (-((auxU k (m n):ℝ)^390))]

end Q484.Quant




