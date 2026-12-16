import Q484.MovingCompare.OrbitAuxSlack
import Q484.MovingCompare.OrbitHeightScale

namespace Q484.MovingCompare
open Q484.Scales Filter

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
theorem orbit_separate_scale {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (C : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
      let W := (m i : ℝ) * smoothR (m i) ^ ((C + 130 : ℕ) : ℝ)
      let R := smoothR (m i)
      let u := auxU k (m i)
      let P := precision a (m i) (D i)
      let height := P + 3*(m i : ℝ)^10
      (u:ℝ)+2 ≤ W ∧ 128 * (u : ℝ) ≤ R ∧
      200 * (u : ℝ) * (W * R) ≤ P ∧ P ≤ height ∧
      (u:ℝ)^400*(W*R+height+1) ≤ (2:ℝ)^u ∧
      (2:ℝ)^((m i:ℝ)^10) ≤ 2^(height/3) := by
  filter_upwards [orbit_height_scale scale k C ha,
    orbit_aux_slack scale hk (show 0 < ((C + 130 : ℕ) : ℝ) by positivity) ha,
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 4)] with i h haux hm hr
  intro W R u P height
  obtain ⟨_,_,hr₀,hp,hp₀,_⟩ := h
  have hR : 4 ≤ R := hr
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hw : R ≤ W := by
    unfold W
    rw [Real.rpow_natCast]
    exact (le_self_pow₀ (by linarith : 1 ≤ R) (by omega : C+130 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hm')
  refine ⟨?_,hr₀,hp,le_add_of_nonneg_right (by positivity),?_,?_⟩
  · change 128*(u:ℝ) ≤ R at hr₀
    linarith only [hw,hR,hr₀]
  · rw [← Real.rpow_natCast (2:ℝ) u]
    exact haux
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change 0 ≤ P at hp₀
    unfold height
    linarith only [hp₀]

end Q484.MovingCompare
