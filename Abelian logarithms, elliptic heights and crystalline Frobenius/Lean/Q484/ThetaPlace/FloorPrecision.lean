import Q484.TraceFull.FloorPrecision

namespace Q484.ThetaPlace
open Q484.Scales

theorem floorPrecision {D : ℝ} {d : ℕ} (m : ℕ) {α R : ℝ} (E : ℝ)
    (hd : 1 ≤ (d:ℝ)) (hl : (d:ℝ) ≤ D) (hu : D ≤ 2*(d:ℝ))
    (ha : 0 < α) (ha1 : α ≤ 1) {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (hr : 8 ≤ R) :
    (d:ℝ)^(-α)/2 ≤ D^(-α) ∧
      precision ((1+θ)*α/2) m d ≤ (m:ℝ)*D^((1+θ)*α) ∧
      (m:ℝ)*D^((1+θ)*α)*R^E ≤ precision ((1+θ)*α/2) m d * R^(E+1) := by
  refine ⟨(Q484.TraceFull.floorPrecision m E hd hl hu ha ha1 hr).1, ?_⟩
  have bound : (1+θ)*α/2 ≤ 1 := by
    nlinarith [mul_lt_mul_of_pos_right ht1 ha]
  have h := (Q484.TraceFull.floorPrecision m E hd hl hu
    (by positivity : 0 < (1+θ)*α/2) bound hr).2
  rw [show 2 * ((1+θ)*α/2) = (1+θ)*α by ring] at h
  exact h

end Q484.ThetaPlace
