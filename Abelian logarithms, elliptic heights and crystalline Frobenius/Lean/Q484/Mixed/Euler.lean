import Mathlib

namespace Q484.Mixed

variable {K : Type*} [NontriviallyNormedField K]

/-- The torus Euler operator in one coordinate, with the remaining
coordinates held fixed (Section 5.1). -/
noncomputable def torusEuler (f : K → K) (x : K) : K := x * deriv f x

/-- The coefficient includes the Laurent monomial in all other coordinates. -/
theorem torusEuler_monomial (c : K) (m : ℤ) :
    torusEuler (fun x : K => c * x ^ m) = fun x => ((m : K) * c) * x ^ m := by
  funext x
  unfold torusEuler
  by_cases hx : x = 0
  · subst x
    by_cases hm : m = 0
    · simp [hm]
    · simp [zero_zpow m hm]
  have hd := (hasDerivAt_zpow m x (Or.inl hx)).const_mul c
  have hpow : x ^ (m - 1) * x = x ^ m := by
    simpa only [zpow_one, sub_add_cancel] using (zpow_add₀ hx (m - 1) 1).symm
  rw [hd.deriv]
  calc
    _ = ((m : K) * c) * (x ^ (m - 1) * x) := by ring
    _ = _ := by rw [hpow]

theorem torusEuler_iterate (c : K) (m : ℤ) (k : ℕ) :
    torusEuler^[k] (fun x : K => c * x ^ m) =
      fun x => ((m : K) ^ k * c) * x ^ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, torusEuler_monomial]
    funext x
    simp only [pow_succ', mul_assoc]

/-- The integral multiplier preserves any coefficient bound. -/
theorem torusEuler_coeff_norm [IsUltrametricDist K] (c : K) (m : ℤ) (k : ℕ) :
    ‖(m : K) ^ k * c‖ ≤ ‖c‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg c)
    (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K m))

theorem torusEuler_iterate_norm [IsUltrametricDist K] (c x : K) (m : ℤ) (k : ℕ) :
    ‖torusEuler^[k] (fun y : K => c * y ^ m) x‖ ≤ ‖c * x ^ m‖ := by
  rw [torusEuler_iterate, norm_mul, norm_mul c]
  exact mul_le_mul_of_nonneg_right (torusEuler_coeff_norm c m k) (norm_nonneg _)

end Q484.Mixed
