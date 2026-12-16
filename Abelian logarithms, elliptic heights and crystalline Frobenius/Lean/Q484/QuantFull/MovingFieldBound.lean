import Q484.Division.Bounds

namespace Q484.QuantTheta
open Q484.Division Filter

theorem movingFieldBound (K : Type) [Field K] [NumberField K] (W : Finset ℕ) (k e : ℕ)
    {M : ℕ → ℕ} (hm : Tendsto M atTop atTop) :
    ∀ᶠ i in atTop, ∀ (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤
        divisionBoundConstant K W * ((M i ^ k : ℕ) : ℝ) ^ (e+1) →
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ (M i : ℝ) ^ (k*(e+1)+1) := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm).eventually
    (eventually_ge_atTop (divisionBoundConstant K W))] with i hi
  intro F _ _ h
  refine h.trans ?_
  rw [Nat.cast_pow, ← pow_mul, pow_succ, mul_comm _ (M i : ℝ)]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

#print axioms movingFieldBound
end Q484.QuantTheta
