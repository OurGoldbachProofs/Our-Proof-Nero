import Q484.Perimeter.Coordinates

namespace Q484.Perimeter

theorem planar_segment {u₀ u u₁ r₀ r r₁ m : ℝ} (h₀ : u₀ < u) (h₁ : u < u₁)
    (h : r = r₀ + m*(u-u₀)) (h' : r₁ = r₀ + m*(u₁-u₀)) :
    (u,r) ∈ segment ℝ (u₀,r₀) (u₁,r₁) := by
  have hd := sub_pos.mpr (h₀.trans h₁)
  let t := (u-u₀)/(u₁-u₀)
  have ht : 0 < t := div_pos (sub_pos.mpr h₀) hd
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith only [h₁])
  have he : t*(u₁-u₀) = u-u₀ := div_mul_cancel₀ _ hd.ne'
  refine ⟨1-t, t, sub_nonneg.mpr ht', ht.le, by ring, ?_⟩
  apply Prod.ext
  · change (1-t)*u₀ + t*u₁ = u
    linarith only [he]
  · change (1-t)*r₀ + t*r₁ = r
    rw [h, h']
    linear_combination m * he

/-- Increasing the reciprocal coordinate moves a point towards the center
while keeping its direction fixed. -/
theorem Chart.ray_point {x : ℝ × ℝ} (c : Chart x) {a : ℝ × ℝ}
    (ha : 0 < c.s (a - x)) {r : ℝ} (hr : c.R a < r) :
    ∃ z, 0 < c.s (z-x) ∧ c.U z = c.U a ∧ c.R z = r ∧ z ∈ segment ℝ x a := by
  have hp : 0 < c.R a := inv_pos.mpr ha
  have hr' := hp.trans hr
  let k := c.R a / r
  have hk : 0 < k := div_pos hp hr'
  have hk' : k ≤ 1 := (div_le_one hr').mpr hr.le
  refine ⟨x + k • (a-x), ?_, c.U_radial a hk, ?_, ?_⟩
  · rw [add_sub_cancel_left, map_smul, smul_eq_mul]
    exact mul_pos hk ha
  · rw [c.R_radial a hk, div_eq_iff hk.ne']
    rw [mul_comm r k]
    exact (div_mul_cancel₀ _ hr'.ne').symm
  · refine ⟨1-k, k, sub_nonneg.mpr hk', hk.le, by ring, ?_⟩
    rw [sub_smul, one_smul, smul_sub]
    abel

end Q484.Perimeter

