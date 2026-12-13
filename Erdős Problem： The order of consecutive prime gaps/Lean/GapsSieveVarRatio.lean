import Mathlib
namespace Gaps.Sieve
theorem var_lower_ratio {K m A B D L T : ℝ} (hk : 0 < K) (hm : 0 ≤ m)
    (hb : 0 < B) (ht : 0 < T) (hA : A = 66*K*T) (hl : 191*m ≤ T)
    (hs : 0.999*B*T ≤ A*L) (hd : A*D ≤ 1.001*B) :
    2.84*m/K * B * D ≤ L^2 := by
  have ha : 0 < A := by rw [hA]; positivity
  apply le_of_mul_le_mul_left _ (show 0 < A^2 by positivity)
  calc
    _ = (2.84*66*m*B*T)*(A*D) := by rw [hA]; field_simp
    _ ≤ (2.84*66*m*B*T)*(1.001*B) := by gcongr
    _ ≤ (0.999*B*T)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ B^2*T by positivity),
        show 0 ≤ B^2*T^2 by positivity]
    _ ≤ (A*L)^2 := by gcongr
    _ = _ := by ring

theorem var_upper_ratio {K m A B D L T : ℝ} (hk : 0 < K) (hm : 0 ≤ m)
    (hb : 0 < B) (ht : 0 < T) (hA : A = 66*K*T) (hl : T ≤ 193*m)
    (hs : A*L ≤ 1.001*B*T) (hL : 0 ≤ L) (hd : 0.999*B ≤ A*D) :
    L^2 ≤ 2.95*m/K * B * D := by
  have ha : 0 < A := by rw [hA]; positivity
  apply le_of_mul_le_mul_left _ (show 0 < A^2 by positivity)
  calc
    _ = (A*L)^2 := by ring
    _ ≤ (1.001*B*T)^2 := by gcongr
    _ ≤ (2.95*66*m*B*T)*(0.999*B) := by
      nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ B^2*T by positivity),
        show 0 ≤ B^2*T^2 by positivity]
    _ ≤ (2.95*66*m*B*T)*(A*D) := by gcongr
    _ = _ := by rw [hA]; field_simp
#print axioms var_upper_ratio
#print axioms var_lower_ratio
end Gaps.Sieve
