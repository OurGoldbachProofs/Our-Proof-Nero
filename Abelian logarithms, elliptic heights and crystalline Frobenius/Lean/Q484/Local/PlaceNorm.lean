import Mathlib

namespace Q484.Local

/-- The three normalization inputs of joint_lift at every receiving place,
including the dyadic case. -/
theorem joint_place_norm {V : Type*} (p : ℕ) [hp : Fact p.Prime]
    (F : V → Type*) [∀ v, NormedField (F v)] [∀ v, NormedAlgebra ℚ_[p] (F v)] :
    0 < Real.log p / Real.log 2 ∧
    (∀ v, ‖(p : F v)‖ = (p : ℝ)⁻¹) ∧
    (∀ v, ‖(p : F v)‖ = Real.exp (-(Real.log p / Real.log 2) * Real.log 2)) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprime : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hn (v : V) : ‖(p : F v)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (F v)) p, norm_algebraMap', Padic.norm_p]
  refine ⟨div_pos (Real.log_pos hprime) htwo, hn, ?_⟩
  intro v
  rw [hn v, neg_mul, div_mul_cancel₀ _ htwo.ne', Real.exp_neg,
    Real.exp_log (lt_trans zero_lt_one hprime)]

end Q484.Local
