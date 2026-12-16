import Q484.MovingCompare.OrbitPrecision

namespace Q484.MovingCompare

theorem orbit_selected_direction {p R m z C δ : ℝ}
    (hp : 1 ≤ p) (hm : 0 ≤ m) (hr : 3 ≤ R) (hz : 0 ≤ z) (hc : 3*z+4 ≤ C)
    (hP : 16*(m*R^C) ≤ p)
    (hd : δ ≤ (2:ℝ)^(-4*p)/2 + (2:ℝ)^(-4*p)/2) :
    (2:ℝ)^(m*R^(2*z+2))*δ ≤ (2:ℝ)^(-3*p) ∧
    (2:ℝ)^(-3*p) ≤ (2:ℝ)^(-(7/4:ℝ)*p)/2 := by
  refine ⟨?_,(orbit_tower_precision hp hr).2.1⟩
  have hδ : δ ≤ (2:ℝ)^(-4*p) := by linarith only [hd]
  refine (mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ (2:ℝ)^(m*R^(2*z+2)))).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hmono := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) (show 2*z+2 ≤ C by linarith)) hm
  linarith only [hmono,hP,hp]

end Q484.MovingCompare
