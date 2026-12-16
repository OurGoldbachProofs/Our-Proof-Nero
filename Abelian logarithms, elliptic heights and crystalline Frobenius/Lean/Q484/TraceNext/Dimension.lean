import Q484.Tensor.Gain
import Q484.Scales.Paper

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Real Filter Asymptotics
set_option maxHeartbeats 1000000

/-- Lines 713–735. Keep the full logarithmic saving from the rectangle
count instead of choosing a fixed multiple of the logarithm of U. -/
theorem rectangle_dimension {A I H d s original error G U Q volume : ℝ} {n : ℕ}
    (ha : 0 < A) (hi : 0 < I) (hh : 0 < H) (ho : 0 < original)
    (hq : 0 < Q) (hv : 0 < volume) (hn : 1 ≤ (n : ℝ)) (hnU : (n : ℝ) ≤ U)
    (hG : 0 ≤ G) (hQ : log (Q / volume) ≤ -G)
    (hsize : log original ≤ s + log d + error)
    (hcount : A * I * H ≤ original * (((⌈volume / Q⌉₊ : ℝ) * Q) / volume)^n)
    (hrep : (n:ℝ) * G ≤ log I)
    (haux : log d + log H + error ≤ (n:ℝ) * (G / 2 - 1)) :
    log (A * I * H) ≤ s + log d + (error + U * exp (-G)) ∧
    G / 2 ≤ s - log A - 2 * log H := by
  have hr := (log_le_iff_le_exp (div_pos hq hv)).mp hQ
  have hpad := log_le_log (mul_pos (mul_pos ha hi) hh)
    (hcount.trans (mul_le_mul_of_nonneg_left (cost_padding hv hq n) ho.le))
  rw [log_mul ho.ne' (by positivity), log_pow] at hpad
  have hc := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < 1 + Q / volume by positivity)) (Nat.cast_nonneg (α := ℝ) n)
  have hs : log (A * I * H) ≤ s + log d + (error + n * (Q / volume)) := by linarith
  refine ⟨hs.trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul hnU hr (div_pos hq hv).le ((Nat.cast_nonneg n).trans hnU)))), ?_⟩
  have hle := mul_le_mul_of_nonneg_left
    (hr.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hG))) (Nat.cast_nonneg (α := ℝ) n)
  have hsub := cost_subtract ha hi hh hs
  linarith [le_mul_of_one_le_left hG hn]

private theorem dimension_growth {X D : ℕ → ℝ} {η : ℝ}
    (hη : 0 < η) (b : ℕ) (hx : Tendsto X atTop atTop)
    (hd : Tendsto D atTop atTop) (hl : X =o[atTop] D) (B : ℝ) :
    ∀ᶠ i in atTop, B * X i ≤ η / 2 * D i - b := by
  filter_upwards [hx.eventually (eventually_ge_atTop 0),
    hd.eventually (eventually_ge_atTop (4 * (b : ℝ) / η)),
    (hl.const_mul_left B).def (show 0 < η / 4 by positivity)] with i _ h1 h2
  have h0 : 0 ≤ D i := (by positivity : 0 ≤ 4 * (b:ℝ) / η).trans h1
  simp only [Real.norm_eq_abs, abs_of_nonneg h0] at h2
  linarith [(div_le_iff₀ hη).mp h1, le_abs_self (B * X i)]

theorem dimension_scales {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (b : ℕ) (C : ℝ) :
    let U := fun i => (auxU k (M i) : ℝ)
    let G := fun i => η / 2 * log (D i : ℝ) - b
    (∀ c : ℝ, (fun i => U i * exp (-G i)) =o[atTop] (fun i => U i ^ (-c))) ∧
    Tendsto (fun i => (G i / 2) / log (U i)) atTop atTop ∧
    ∀ᶠ i in atTop, C * log (smoothR (M i)) ≤ G i / 2 - 1 ∧ 0 ≤ G i := by
  intro U G
  have hu : Tendsto U atTop atTop := tendsto_natCast_atTop_atTop.comp ((U_top hk).comp h.m_top)
  have hlu : Tendsto (fun i => log (U i)) atTop atTop := tendsto_log_atTop.comp hu
  have hld : Tendsto (fun i => log (D i : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.D_top)
  have hlr : Tendsto (fun i => log (smoothR (M i))) atTop atTop :=
    tendsto_log_atTop.comp (smooth_top.comp h.m_top)
  have hg : ∀ B : ℝ, ∀ᶠ i in atTop, B * log (U i) ≤ G i :=
    dimension_growth hη b hlu hld (((U_log k).comp_tendsto h.m_top).trans h.log_R)
  refine ⟨fun c => gain_padding U U G (fun i => exp (-G i)) 1 c hlu hg ?_, ?_, ?_⟩
  · filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
    exact ⟨hi,hi,exp_pos _,by simp,by simp⟩
  · refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hg (2*a), hlu.eventually (eventually_gt_atTop 0)] with i hi hp
    exact (le_div_iff₀ hp).mpr (by linarith)
  · filter_upwards [dimension_growth hη b hlr hld h.log_R (2*C+2),
      hlr.eventually (eventually_ge_atTop 1), hg 0] with i hi hp h0
    change (2*C+2) * log (smoothR (M i)) ≤ G i at hi
    exact ⟨by linarith, by simpa using h0⟩

end Q484.TraceNext
