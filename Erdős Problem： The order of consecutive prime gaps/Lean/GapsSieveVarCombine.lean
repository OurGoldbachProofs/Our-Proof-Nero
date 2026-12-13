import GapsSieveVarAPI
open Finset Filter Topology
namespace Gaps.Sieve
set_option maxHeartbeats 1500000 in
theorem estimates_from_integrals (ht : WeightedTransfer)
    (int1 : ∀ {s : ℝ}, 0 < s → Tendsto (fun k : ℕ =>
      varA k / Real.log k * ∫ t in (0:ℝ)..s, varG k t) atTop (𝓝 1))
    (int2 : ∀ {s : ℝ}, 0 < s → Tendsto (fun k : ℕ =>
      varA k * ∫ t in (0:ℝ)..s, varG k t ^ 2) atTop (𝓝 1))
    (int3 : ∀ {s : ℝ}, 0 < s → Tendsto (fun k : ℕ =>
      (k:ℝ) * varA k * ∫ t in (0:ℝ)..s, t * varG k t ^ 2) atTop (𝓝 (1/66)))
    (int4 : ∀ {s : ℝ}, 0 < s → Tendsto (fun k : ℕ =>
      (k:ℝ) * varA k * ∫ t in (0:ℝ)..s, t^2 * varG k t ^ 2) atTop (𝓝 0)) :
    ∀ᶠ K : ℕ in atTop, ∀ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C → VarEstimates K N W := by
  have hs : (0:ℝ) < 1/20 := by norm_num
  have hs' : (0:ℝ) < 1/1000 := by norm_num
  have ep : (0:ℝ) < 0.001 := by norm_num
  have h1 := normalized_limit ht hs.le (f := varG) (fun k => varG_continuousOn k _) (int1 hs) ep
  have h0 := normalized_limit ht hs'.le (f := varG) (fun k => varG_continuousOn k _) (int1 hs') ep
  have h2 := normalized_limit ht hs.le (f := fun k t => varG k t ^ 2)
    (fun k => (varG_continuousOn k _).pow 2) (int2 hs) ep
  have h3 := normalized_limit ht hs.le (f := fun k t => t * varG k t ^ 2)
    (fun k => continuousOn_id.mul ((varG_continuousOn k _).pow 2)) (int3 hs) ep
  have h4 := normalized_limit ht hs.le (f := fun k t => t^2 * varG k t ^ 2)
    (fun k => (continuousOn_id.pow 2).mul ((varG_continuousOn k _).pow 2)) (int4 hs)
    (show (0:ℝ) < 1/3000000 by norm_num)
  filter_upwards [h0,h1,h2,h3,h4,eventually_gt_atTop 1] with K f0 f1 f2 f3 f4 hk
  intro C
  filter_upwards [f0 C,f1 C,f2 C,f3 C,f4 C,varB_pos] with N g0 g1 g2 g3 g4 hb
  intro W hw hw'
  have hB := hb W hw
  have hK : (1:ℝ) < K := by exact_mod_cast hk
  have hlog := Real.log_pos hK
  have ha : 0 < varA K := by unfold varA; positivity
  have low : 0.999*varB W N ≤ varA K*varD W N K := by
    unfold varD
    convert (g2 W hw hw').1 using 2 <;> norm_num
  have high : varA K*varD W N K ≤ 1.001*varB W N := by
    unfold varD
    convert (g2 W hw hw').2 using 2 <;> norm_num
  have hd : 0 < varD W N K := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) low) ha.le
  refine ⟨ha,hB,hd,low,high,?_,?_,?_,?_⟩
  · intro m hm
    refine var_upper_ratio (A := varA K) (by positivity) (by positivity) hB hlog rfl hm ?_ ?_ low
    · have h := (g1 W hw hw').2
      rw [div_mul_eq_mul_div, div_le_iff₀ hlog] at h
      simpa only [show (1:ℝ)+0.001 = 1.001 by norm_num] using h
    · apply sum_nonneg
      intro d hd'
      have hp := varA_nonneg K
      have hlog' := Real.log_natCast_nonneg d
      have hN := Real.log_natCast_nonneg N
      unfold varG
      positivity
  · intro m hm
    refine var_lower_ratio (A := varA K) (by positivity) (by positivity) hB hlog rfl hm ?_ high
    have h := (g0 W hw hw').1
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog] at h
    simpa only [show (1:ℝ)-0.001 = 0.999 by norm_num] using h
  · apply le_of_mul_le_mul_left _ ha
    have h := (g3 W hw hw').2
    rw [show (fun t => varG K t ^ 2 * t) = (fun t => t * varG K t ^ 2) from funext fun _ => mul_comm _ _]
    linarith only [h, low, hB]
  · apply le_of_mul_le_mul_left _ ha
    have h := (g4 W hw hw').2
    rw [show (fun t => varG K t ^ 2 * t^2) = (fun t => t^2 * varG K t ^ 2) from funext fun _ => mul_comm _ _]
    linarith only [h, low, hB]
#print axioms estimates_from_integrals
end Gaps.Sieve
