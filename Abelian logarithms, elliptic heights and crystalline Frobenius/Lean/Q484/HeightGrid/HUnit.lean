import Q484.HeightGrid.HExp

namespace Q484.HeightGrid
open PowerSeries
noncomputable section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
    {P Q : PowerSeries K} {B : ℝ}

theorem hCoeff_one_sub (hp : constantCoeff P = 0)
    (hP : ∀ n, ‖P.coeff n‖ ≤ B^n) (n : ℕ) : ‖(1-P).coeff n‖ ≤ B^n := by
  by_cases hn : n = 0
  · subst n
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hp]
  simpa [map_sub, PowerSeries.coeff_one, hn] using hP n

def hUnit (P Q : PowerSeries K) : PowerSeries K := -((1-P) * (1-Q)⁻¹)

@[simp] theorem hUnit_zero (hp : constantCoeff P = 0) (hq : constantCoeff Q = 0) :
    constantCoeff (hUnit P Q) = -1 := by
  simp [hUnit, hp, hq]



theorem hCoeff_unit (hp : constantCoeff P = 0) (hq : constantCoeff Q = 0)
    (hB : 0 ≤ B) (hP : ∀ n, ‖P.coeff n‖ ≤ B^n) (hQ : ∀ n, ‖Q.coeff n‖ ≤ B^n)
    (n : ℕ) : ‖(hUnit P Q).coeff n‖ ≤ B^n := by
  rw [hUnit, map_neg, norm_neg]
  exact hSeries_mul_bound (hCoeff_one_sub hp hP)
    (hSeries_inv_bound (f := 1-Q) (by simp [hq]) (hCoeff_one_sub hq hQ) hB) hB n

theorem hCoeff_point_mul {A : ℝ} {x : K} (hp : constantCoeff P = 0)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hx : ‖x‖ ≤ A)
    (hP : ∀ n, ‖P.coeff n‖ ≤ B^n) (n : ℕ) :
    ‖(C x * P).coeff n‖ ≤ (A*B)^n := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hp]
  | succ n =>
    rw [PowerSeries.coeff_C_mul, norm_mul, mul_pow]
    exact mul_le_mul (hx.trans (le_self_pow₀ hA (Nat.succ_ne_zero n)))
      (hP _) (norm_nonneg _) (by have : 0 ≤ A := zero_le_one.trans hA; positivity)

theorem hUnit_point {A : ℝ} (x y : K) (rInv qInv : PowerSeries K)
    (hr : constantCoeff rInv = 0) (hq : constantCoeff qInv = 0)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A)
    (hR : ∀ n, ‖rInv.coeff n‖ ≤ B^n) (hQ : ∀ n, ‖qInv.coeff n‖ ≤ B^n) :
    constantCoeff (hUnit (C y * rInv) (C x * qInv)) = -1 ∧
    ∀ n, ‖(hUnit (C y * rInv) (C x * qInv)).coeff n‖ ≤ (A*B)^n := by
  have hu : constantCoeff (C y * rInv) = 0 := by simp [hr]
  have hv : constantCoeff (C x * qInv) = 0 := by simp [hq]
  exact ⟨hUnit_zero hu hv, hCoeff_unit hu hv (mul_nonneg (zero_le_one.trans hA) hB)
    (hCoeff_point_mul hr hA hB hy hR) (hCoeff_point_mul hq hA hB hx hQ)⟩

end
end Q484.HeightGrid
