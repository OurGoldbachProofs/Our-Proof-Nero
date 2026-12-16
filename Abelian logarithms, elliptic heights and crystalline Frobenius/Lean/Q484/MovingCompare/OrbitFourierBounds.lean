import Q484.MovingCompare.OrbitRegisterPrecision
import Q484.MovingCompare.OrbitTensorPrecision

namespace Q484.MovingCompare

set_option maxHeartbeats 800000 in
theorem orbit_fourier_bounds {p R m α mass B : ℝ} {t : ℕ}
    (hm : 1 ≤ m) (hp : m ≤ p) (hr : 20 ≤ R) (hα : 0 ≤ α)
    (ht : t ≤ ⌈R⌉₊^2) (h₀ : 0 ≤ mass) (hb : mass ≤ B)
    (hB : B ≤ (2:ℝ)^(2*(m*R^(α+2+3)))) :
    let bits := ⌈p*R^(α+2+3+3)⌉₊
    mass^t ≤ (2:ℝ)^(m*R^(α+2+3+3)) ∧
    (t:ℝ)*(1/2:ℝ)^bits*(B+(1/2:ℝ)^bits)^(t-1) ≤ (2:ℝ)^(-(7/4:ℝ)*p)/2 := by
  intro bits
  have hR : 1 ≤ R := by linarith
  have hRp : 0 < R := by linarith
  have hm₀ := zero_le_one.trans hm
  have hp₁ := hm.trans hp
  constructor
  · refine (pow_le_pow_left₀ h₀ (hb.trans hB) t).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hceil : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hR)]
    have ht' : (t:ℝ) ≤ (2*R)^2 :=
      (show (t:ℝ) ≤ (⌈R⌉₊:ℝ)^2 by exact_mod_cast ht).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 2)
    rw [Real.rpow_add hRp (α+2+3) 3,show R^(3:ℝ) = R^3 by norm_cast]
    have hu := mul_le_mul_of_nonneg_left (show 8 ≤ R by linarith) (sq_nonneg R)
    calc
      _ = m*R^(α+2+3)*(2*(t:ℝ)) := by ring
      _ ≤ m*R^(α+2+3)*R^3 := mul_le_mul_of_nonneg_left (by nlinarith only [ht',hu]) (by positivity)
      _ = _ := by ring
  · rw [← (orbit_tower_precision hp₁ (by linarith : 3 ≤ R)).2.2]
    refine orbit_tensor_precision (by positivity) (h₀.trans hb) hB hp₁ ?_
    exact orbit_register_precision hp₁ hr hα ht
      (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ R^(α+2+3))) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)

end Q484.MovingCompare

