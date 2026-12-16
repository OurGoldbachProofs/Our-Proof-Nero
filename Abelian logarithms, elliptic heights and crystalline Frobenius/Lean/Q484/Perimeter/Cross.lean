import Mathlib

namespace Q484.Perimeter

/-- The chord from the upper initial point to a point below both lines
intersects the segment from the lower initial point to the lines' meeting. -/
theorem chord_cross {u₀ u₁ u r₀ r₁ r₂ r m n : ℝ}
    (hu : u₀ < u₁) (hr : r₀ < r₁) (hy : u₀ ≤ u)
    (hm : r ≤ r₀ + m*(u-u₀)) (hn : r ≤ r₁ + n*(u-u₀))
    (hp : r₂ = r₀ + m*(u₁-u₀)) (hq : r₂ = r₁ + n*(u₁-u₀)) :
    ∃ w, w ∈ segment ℝ (u₀,r₁) (u,r) ∧ w ∈ segment ℝ (u₀,r₀) (u₁,r₂) := by
  let D := r₁ - r + m*(u-u₀)
  have hd : r₁-r₀ ≤ D := by unfold D; linarith only [hm]
  have hD : 0 < D := lt_of_lt_of_le (sub_pos.mpr hr) hd
  have hx : 0 < u₁-u₀ := sub_pos.mpr hu
  have hy' : 0 ≤ u-u₀ := sub_nonneg.mpr hy
  let t := (r₁-r₀)/D
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.le) hD.le
  have ht' : t ≤ 1 := (div_le_one hD).mpr hd
  have hmeet : (m-n)*(u₁-u₀) = r₁-r₀ := by linarith only [hp,hq]
  have hbound : t*(u-u₀) ≤ u₁-u₀ := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ hD, ← hmeet]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hn hx.le]
  let s := t*(u-u₀)/(u₁-u₀)
  have hs : 0 ≤ s := div_nonneg (mul_nonneg ht hy') hx.le
  have hs' : s ≤ 1 := (div_le_one hx).mpr hbound
  have hsx : s*(u₁-u₀) = t*(u-u₀) := div_mul_cancel₀ _ hx.ne'
  have htr : t*(r₁-r+m*(u-u₀)) = r₁-r₀ := div_mul_cancel₀ _ hD.ne'
  refine ⟨(1-t) • (u₀,r₁) + t • (u,r),
    ⟨1-t,t,sub_nonneg.mpr ht',ht,by ring,rfl⟩,
    ⟨1-s,s,sub_nonneg.mpr hs',hs,by ring,?_⟩⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  · linarith only [hsx]
  · linarith only [htr, congrArg (fun z : ℝ => m*z) hsx,
      congrArg (fun z : ℝ => s*z) hp]

end Q484.Perimeter
