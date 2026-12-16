import Q484.Scales.LogScale
import Q484.Smooth.GlobalFull

namespace Q484.Upper
open Q484.Scales Q484.Smooth Filter
set_option maxHeartbeats 1000000

private theorem targetPower (r : ℕ) {c : ℝ} (hc : 2 ≤ c) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^r ≤ (2:ℝ)^(smoothR m ^ c) := by
  filter_upwards [eventually_ge_atTop 4, smooth_top.eventually (eventually_ge_atTop (r:ℝ)),
    smooth_top.eventually (eventually_ge_atTop 1)] with m hm hr hs
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hx : 2 ≤ X m := by
    rw [X, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith : (2:ℝ)^2 ≤ m)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  have hy : 1 ≤ Real.logb 2 (X m) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact Real.log_le_log h₂ hx
  have hxR : X m ≤ smoothR m := by
    calc
      X m = (2:ℝ)^(Real.logb 2 (X m)) :=
        (Real.rpow_logb h₂ (by norm_num) (by linarith : 0 < X m)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  calc
    (m:ℝ)^r = ((2:ℝ)^(X m))^r := by
      rw [X, Real.rpow_logb h₂ (by norm_num) (by linarith : (0:ℝ) < m)]
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast h₂.le]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      refine (mul_le_mul hxR hr (Nat.cast_nonneg _) (smoothR_pos m).le).trans ?_
      rw [← sq, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hs hc

theorem targetHeight (α : Type) [Fintype α] [DecidableEq α] (d k : ℕ)
    (D : ℝ) (hD : 1 ≤ D) (h : (α → Fin d) → ℂ) (c : ℝ) (hc : 2 ≤ c) :
    ∀ᶠ m : ℕ in atTop, ∀ J₀ : ℕ, J₀ ≤ m^2 → ∀ δ : ℝ, δ ≤ 1 →
      ∀ M₀ : α → Matrix (Fin d) (Fin d) ℂ, (∀ t i j, ‖M₀ t i j‖ ≤ D) →
      1 + d * (D * (((m^k:ℕ):ℝ) + ((m^k:ℕ):ℝ) * J₀)) ≤ Real.exp (smoothR m ^ c) ∧
      (((m^k:ℕ):ℝ)*J₀)^Fintype.card α ≤ (2:ℝ)^(smoothR m ^ c) ∧
      ∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ (2:ℝ)^(smoothR m ^ c) := by
  have top : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [targetPower (k+2+1) hc, targetPower ((k+2)*Fintype.card α) hc,
    targetPower 1 hc, top.eventually (eventually_ge_atTop (1+2*d*D)),
    top.eventually (eventually_ge_atTop ((∑ i, D^Fintype.card α * ‖h i‖)+1)),
    top.eventually (eventually_ge_atTop 1)] with m hr hp ht hm hh hm₁
  intro J₀ hJ δ hδ M₀ hM
  have hJ' : (J₀:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hJ
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hu : (m:ℝ)^k * J₀ ≤ (m:ℝ)^(k+2) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hJ' (by positivity)
  simp only [Nat.cast_pow]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := one_le_pow₀ hm₁ (n := k+2)
    have h2 := pow_le_pow_right₀ hm₁ (show k ≤ k+2 by omega)
    have hx := mul_le_mul_of_nonneg_left (add_le_add h2 hu)
      (show 0 ≤ (d:ℝ)*D by positivity)
    refine le_trans ?_ (hr.trans ?_)
    · rw [pow_succ]
      linarith only [h1, hx, mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (m:ℝ)^(k+2))]
    · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
      have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_of_le_one_left (Real.rpow_pos_of_pos (smoothR_pos m) c).le hl
  · rw [pow_mul] at hp
    exact (pow_le_pow_left₀ (by positivity) hu _).trans hp
  · intro g
    rw [pow_one] at ht
    refine le_trans (add_le_add ?_ hδ) (hh.trans ht)
    unfold globalFullTransform
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun t _ => norm_nonneg (M₀ t (i t) (g t))) (fun t _ => hM t (i t) (g t)))

end Q484.Upper