import Q484.Smooth.RoundBudget

namespace Q484.Smooth

theorem precision_cost {M U : ℕ} (hu : 4 ≤ U) (hm : U^400 ≤ M) :
    U + (U*U + U + M*U) + (U^400 + 1) ≤ M*U^3 := by
  have h : U ≤ M := (Nat.le_self_pow (by decide : 400 ≠ 0) U).trans hm
  have ha : M ≤ M*U := Nat.le_mul_of_pos_right M (by omega)
  have hb : U*U ≤ M*U := Nat.mul_le_mul_right U h
  have hc : 6 ≤ U*U := by nlinarith
  calc
    _ ≤ M*U*6 := by omega
    _ ≤ M*U*(U*U) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

theorem precision_budget {M U P : ℕ} (hu : 4 ≤ U) (hm : U^400 ≤ M)
    (hp : M*U^3 ≤ P) :
    (2 : ℝ)^(U + (U*U + U + M*U)) / 2^P ≤ 1 / 2^(U^400 + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((precision_cost hu hm).trans hp)

end Q484.Smooth
