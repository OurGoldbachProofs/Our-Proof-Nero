import Q484.Compression.CollapsedRank
import Q484.Upper.NodeSelectionScale
import Q484.MovingCompare.Spaces

import Q484.Scales.Paper
namespace Q484.QuantTheta
open Q484.Scales Q484.Compression Q484.Upper Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 2400000

theorem receiveDegree {θ : ℝ} (ht : 0 < θ) {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (deg : ℕ)
    {b₀ : ℝ} (hb₀ : 43 ≤ b₀) :
    ∀ᶠ i in atTop,
    let m := M i
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let size := (m:ℝ)*(D i:ℝ)^((1+θ)*exponent d k)
    (J+full.card*(m-1))*deg ≤ ⌊size*R^b₀⌋₊ := by
  filter_upwards [nodeSelectionScale scale (Fin 1) k (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ)<1),
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (deg:ℝ))]
    with i hf hm hd hr hdeg
  intro m β R J P₁ full size
  let T := J+full.card*(m-1)
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hm₀ := zero_lt_one.trans_le hm₁
  have hR : 8 ≤ R := hr
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ := zero_lt_one.trans_le hR₁
  have hf' : (Fintype.card (Fin k → β):ℝ) ≤ R := by
    have h := (Nat.cast_le (α:=ℝ)).mpr
      (Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1)))
    rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin 1,mul_one] at h
    rw [Fintype.card_fun]
    exact h.trans (by simpa only [Real.rpow_one] using hf.1)
  have hT : (T:ℝ) ≤ (m:ℝ)*R^41 := by
    have h₁ : 1 ≤ (m:ℝ)*R^40 := one_le_mul_of_one_le_of_one_le hm₁ (one_le_pow₀ hR₁)
    have h₂ : (J:ℝ) < (m:ℝ)*R^20+1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ := mul_le_mul hf' (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m 1))
      (Nat.cast_nonneg _) hR₀.le
    have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁
      (by decide : 20 ≤ 40)) hm₀.le
    have h₅ := mul_le_mul_of_nonneg_left (le_self_pow₀ hR₁
      (by decide : (40:ℕ) ≠ 0)) hm₀.le
    simp only [T, full, collapsedFull, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_mul]
    rw [pow_succ R 40,← mul_assoc]
    linarith only [h₁,h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_left hR
      (show 0 ≤ (m:ℝ)*R^40 by positivity)]
  have hd₁ : 1 ≤ (D i:ℝ) := by exact_mod_cast hd
  have hs : (m:ℝ) ≤ size := le_mul_of_one_le_right hm₀.le
    (Real.one_le_rpow hd₁ (by unfold exponent; positivity : 0 ≤ (1+θ)*exponent d k))
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (m:ℝ)*R^41*R := mul_le_mul hT hdeg (Nat.cast_nonneg deg) (by positivity)
    _ = (m:ℝ)*R^42 := by rw [pow_succ R 41, mul_assoc]
    _ ≤ size*R^b₀ := by
      refine mul_le_mul hs ?_ (by positivity) (hm₀.le.trans hs)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num; linarith)


#print axioms receiveDegree
set_option maxHeartbeats 2000000

private theorem receiveSize (B vcount degree : ℕ) {m R A : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 2^R) (hr : 1 ≤ R)
    (hc : (vcount:ℝ)+1+B*(vcount:ℝ) ≤ R) (hd : (degree:ℝ) ≤ A) :
    ((degree:ℝ)+1)^vcount * ((2:ℝ)^A * ((m^B)^degree)^vcount) ≤
      (2:ℝ)^(A*R^2) := by
  have hA := (Nat.cast_nonneg (α := ℝ) degree).trans hd
  have hR := zero_le_one.trans hr
  have h2 : (0:ℝ) < 2 := by norm_num
  have hdeg : (degree:ℝ)+1 ≤ (2:ℝ)^(degree:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show degree+1 ≤ 2^degree from Nat.lt_two_pow_self)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hdeg vcount)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hm hm' B) degree) vcount)
      (by positivity)) (by positivity) (by positivity)).trans ?_
  simp only [← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ ≤ A*vcount + (A + R*B*A*vcount) := by gcongr
    _ ≤ (A*R)*((vcount:ℝ)+1+B*(vcount:ℝ)) := by
      have ha : A ≤ A*R := le_mul_of_one_le_right hA hr
      linarith only [ha,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) vcount)]
    _ ≤ (A*R)*R := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem receiveScale {θ : ℝ} (ht : 0 < θ) {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (B vcount : ℕ)
    {b₀ z : ℝ} (hb₀ : 43 ≤ b₀) (hz : b₀+5 ≤ z) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let P := (m:ℝ)*(deg i:ℝ)^((1+θ)*exponent d k)
    ∀ degree : ℕ, degree ≤ ⌊P*R^b₀⌋₊ →
      ((degree:ℝ)+1)^vcount * ((2:ℝ)^(P*R^b₀) * (((m:ℝ)^B)^degree)^vcount) ≤
        (2:ℝ)^(P*R^(z-1)) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2),
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop ((vcount:ℝ)+1+B*(vcount:ℝ))),
    (scale.U_R 1 1 zero_lt_one).def zero_lt_one] with i hm hc hu
  intro m R P degree hdegree
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 ≤ R := le_trans (by
    linarith [Nat.cast_nonneg (α := ℝ) vcount, show (0:ℝ) ≤ B*(vcount:ℝ) by positivity] :
      (1:ℝ) ≤ (vcount:ℝ)+1+B*(vcount:ℝ)) hc
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hP : 0 ≤ P := by unfold P; positivity
  have hx : 1 ≤ X m := by
    unfold X Real.logb
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hm2
  have hU : (auxU 1 m:ℝ) ≤ R := by
    change ‖(auxU 1 m:ℝ)^(1:ℝ)‖ ≤ 1 * ‖R^(1:ℝ)‖ at hu
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_pos hR] using hu
  have hm' : (m:ℝ) ≤ 2^R := by
    have hX : X m ≤ R :=
      (show X m ≤ X m^(10*1:ℕ) by
        simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 10*1)).trans
        ((Nat.le_ceil _).trans hU)
    exact (Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num)
      (by linarith : (0:ℝ) < m)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hX)
  have hd : (degree:ℝ) ≤ P*R^b₀ :=
    (Nat.cast_le.mpr hdegree).trans (Nat.floor_le (by positivity))
  refine (receiveSize B vcount degree (Nat.cast_nonneg m) hm' hr hc hd).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_assoc, ← Real.rpow_natCast R 2, ← Real.rpow_add hR]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by
    norm_num; linarith)) hP

#print axioms receiveScale
end Q484.QuantTheta


