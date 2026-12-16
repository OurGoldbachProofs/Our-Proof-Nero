import Q484.Upper.RawPhaseHeight

namespace Q484.Upper
set_option maxHeartbeats 1500000

theorem phasePerturbBudget {n s κ m K : ℕ} {v a P H r ε R z : ℝ}
    (hR : 12 ≤ R) (ht : 12 ≤ R^z)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hp : 0 ≤ P) (hh : 0 ≤ H)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 0 ≤ ε)
    (hn : (n:ℝ) ≤ 2^((m:ℝ)*R^z)) (hv' : v ≤ 2^((m:ℝ)*R^z))
    (ha' : a ≤ 2^((m:ℝ)*R^z)) (hk : (K:ℝ) ≤ 2^((m:ℝ)*R^z))
    (hs : (s:ℝ) ≤ 2^(R^z)) (hc : (κ:ℝ) ≤ 2^(R^z))
    (hp' : P ≤ 2^(R^z)) (hh' : H ≤ 2^(R^z)) (hk' : (K:ℝ) ≤ 2*m*R^z) :
    let L := max 1 (r * ((κ:ℝ) * (P * H)))
    let η := r * ((κ:ℝ) * (P * ε))
    (n:ℝ)^2 * v * a * (1 * (K:ℝ) * (max 1 ((s:ℝ) * L))^K * η) ≤
      (2:ℝ)^((m:ℝ)*R^(2*z+2))*ε := by
  intro L η
  by_cases hm : m = 0
  · subst m
    have hK : K = 0 := by simpa using hk'
    simp [hK, he]
  let t := R^z
  have ht' : 12 ≤ t := ht
  have ht0 : 0 ≤ t := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hL : L ≤ max 1 ((κ:ℝ)*(P*H)) :=
    max_le_max le_rfl (mul_le_of_le_one_left (by positivity) hr')
  have hη : η ≤ (2:ℝ)^t * (2^t * ε) := by
    unfold η
    exact (mul_le_of_le_one_left (by positivity) hr').trans
      (mul_le_mul hc (mul_le_mul_of_nonneg_right hp' he) (by positivity) (by positivity))
  have hb := rawPhaseHeight (show 1 ≤ t by linarith) hp hh hv ha hn hv' ha' hs hc hp' hh' hk'
  have hbase : (n:ℝ)^2*v*a*(max 1 ((s:ℝ)*L))^K ≤ (2:ℝ)^(12*m*t^2) := by
    refine le_trans ?_ hb
    have hL0 : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
    gcongr
  have hη0 : 0 ≤ η := by unfold η; positivity
  calc
    _ = ((n:ℝ)^2*v*a*(max 1 ((s:ℝ)*L))^K) * K * η := by ring
    _ ≤ (2:ℝ)^(12*m*t^2) * 2^((m:ℝ)*t) * (2^t * (2^t * ε)) := by
      exact mul_le_mul (mul_le_mul hbase hk (by positivity) (by positivity))
        hη hη0 (by positivity)
    _ = (2:ℝ)^(12*m*t^2 + m*t + t + t)*ε := by
      simp only [Real.rpow_add h₂, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ he
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hR0 : 0 < R := by linarith
      rw [Real.rpow_add hR0, mul_comm (2:ℝ) z, Real.rpow_mul hR0.le,
        Real.rpow_two, Real.rpow_two]
      change _ ≤ (m:ℝ)*(t^2*R^2)
      have h1 : t ≤ (m:ℝ)*t := le_mul_of_one_le_left ht0 hm1
      have h2 : (m:ℝ)*t ≤ (m:ℝ)*t^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      have h3 : (15:ℝ) ≤ R^2 := by nlinarith
      linarith only [h1, h2, mul_le_mul_of_nonneg_left h3
        (show 0 ≤ (m:ℝ)*t^2 by positivity)]

end Q484.Upper