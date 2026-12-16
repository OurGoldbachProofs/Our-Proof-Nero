import Q484.AddChange.IntegerCost
import Q484.Local.CoefficientHeight

namespace Q484.AddChange
open NumberField Q484.Local

/-- The whole grid in the unit interval shares one denominator. -/
theorem ratioEnvelope {L : Type*} [Field L] [NumberField L] (N : ℕ) (hN : 0 < N) :
    jointEnvelope (K := L) (fun z => ∃ j : ℕ, j ≤ N ∧ (j : L) / N = z)
      (Real.log N) := by
  refine ⟨fun v => Real.log ((v (N : L))⁻¹), fun _ => 0,
    integerLog_nonneg N, fun _ => le_rfl, ?_, ?_, ?_⟩
  · rintro v _ ⟨j, _, rfl⟩
    have hv : 0 < v (N : L) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _)
      (Ne.symm ((map_ne_zero v).mpr (by exact_mod_cast hN.ne')))
    have hj : v (j : L) ≤ 1 :=
      (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
        (by simp) (map_one v)
    rw [Real.exp_log (inv_pos.mpr hv), map_div₀, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_pos.mpr hv).le hj
  · rintro v _ ⟨j, hj, rfl⟩
    rw [InfinitePlace.norm_embedding_eq, map_div₀, InfinitePlace.map_natCast,
      InfinitePlace.map_natCast, Real.exp_zero]
    exact (div_le_one (by positivity : 0 < (N : ℝ))).mpr (by exact_mod_cast hj)
  · intro s
    simpa only [coefficientCost, mul_zero, Finset.sum_const_zero, add_zero] using
      integerCost_le N hN s

end Q484.AddChange
