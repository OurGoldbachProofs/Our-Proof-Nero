import Q484.Smooth.SimplexInterpolationNorm

namespace Q484.Upper
open Q484.Smooth
set_option maxHeartbeats 1500000

theorem rawSimplexGrowthBound {α β : Type} [Fintype α] [Fintype β]
    {d J : ℕ} {B t : ℝ} (ht : 12 ≤ t)
    (ha : (Fintype.card α:ℝ) ≤ t) (hb : (Fintype.card β:ℝ) ≤ t)
    (hd : (d:ℝ) ≤ t) (hB : 1 ≤ B) (hB' : B ≤ 2^t)
    (hJ : (J:ℝ) ≤ 2^(t+t)) :
    simplexLoss d J B ^ Fintype.card (α × β) ≤ (2:ℝ)^((J:ℝ)*t^4) := by
  have hp : (0:ℝ) < 2 := by norm_num
  have ht' : 0 ≤ t := by linarith
  have he : 1 ≤ (2:ℝ)^t := hB.trans hB'
  have hde : (d:ℝ) ≤ 2^t := by
    have hh : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
    rw [← Real.rpow_natCast] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd)
  have he2 : (2:ℝ)^t ≤ 2^(t+t) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : 4*(2:ℝ)^(t+t) ≤ 2^(4*t) := by
    calc
      _ = (2:ℝ)^((2:ℝ)+(t+t)) := by rw [Real.rpow_add hp 2 (t+t), Real.rpow_two]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h₁ : (J:ℝ)+d+1+J ≤ 2^(4*t) := by linarith
  have h₂ : (d:ℝ)*B+B+1 ≤ 2^(4*t) := by
    have hprod := mul_le_mul hde hB' (by linarith : 0 ≤ B) (by positivity)
    rw [← Real.rpow_add hp] at hprod
    linarith
  have h₃ : (J:ℝ)+1 ≤ 2^(4*t) := by linarith
  have hpow (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2^(4*t)) (n : ℕ) (hn : n ≤ J) :
      x^n ≤ (2:ℝ)^(4*t*(J:ℝ)) := by
    rw [Real.rpow_mul hp.le, Real.rpow_natCast]
    exact (pow_le_pow_left₀ hx hx' n).trans
      (pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) (by positivity)) hn)
  have hB₀ : 0 ≤ B := by linarith
  have hl : simplexLoss d J B ≤ (2:ℝ)^(12*t*(J:ℝ)) := by
    rw [show 12*t*(J:ℝ) = 4*t*J+4*t*J+4*t*J by ring, Real.rpow_add hp, Real.rpow_add hp]
    exact mul_le_mul (mul_le_mul (hpow ((J:ℝ)+d+1+J) (by positivity) h₁ (J-1) (Nat.sub_le _ _))
      (hpow ((d:ℝ)*B+B+1) (by positivity) h₂ (J-1) (Nat.sub_le _ _)) (by positivity) (by positivity))
      (hpow ((J:ℝ)+1) (by positivity) h₃ J le_rfl) (by positivity) (by positivity)
  refine (pow_le_pow_left₀ (by unfold simplexLoss; positivity) hl _).trans ?_
  rw [← Real.rpow_mul_natCast hp.le] 
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ (t*t*(J:ℝ))*(t*t) := by gcongr
    _ = _ := by ring

theorem rawSimplexGrowth {α β : Type} [Fintype α] [Fintype β]
    {d J m : ℕ} {B t : ℝ} (ht : 12 ≤ t)
    (ha : (Fintype.card α:ℝ) ≤ t) (hb : (Fintype.card β:ℝ) ≤ t)
    (hd : (d:ℝ) ≤ t) (hB : 1 ≤ B) (hB' : B ≤ 2^t)
    (hm : (m:ℝ) ≤ 2^t) (hJ : (J:ℝ) ≤ m*t) :
    simplexLoss d J B ^ Fintype.card (α × β) ≤ (2:ℝ)^((m:ℝ)*t^5) := by
  have ht' : 0 ≤ t := by linarith
  have he : t ≤ (2:ℝ)^t := by
    have hh : (⌊t⌋₊:ℝ)+1 ≤ (2:ℝ)^⌊t⌋₊ := by
      exact_mod_cast (show ⌊t⌋₊+1 ≤ 2^⌊t⌋₊ from Nat.lt_two_pow_self)
    rw [← Real.rpow_natCast] at hh
    exact (Nat.lt_floor_add_one t).le.trans (hh.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht')))
  have hj : (J:ℝ) ≤ 2^(t+t) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact hJ.trans (mul_le_mul hm he ht' (by positivity))
  refine (rawSimplexGrowthBound ht ha hb hd hB hB' hj).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ t^4)).trans (le_of_eq (by ring))

end Q484.Upper


