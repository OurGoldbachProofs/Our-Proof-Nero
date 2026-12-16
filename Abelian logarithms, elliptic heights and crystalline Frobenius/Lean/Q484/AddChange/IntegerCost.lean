import Q484.Local.PlaceProduct

namespace Q484.AddChange
open NumberField Module

variable {F : Type*} [Field F] [NumberField F]

theorem integerLog_nonneg (M : ℕ) (v : FinitePlace F) :
    0 ≤ Real.log ((v (M : F))⁻¹) := by
  rw [Real.log_inv]
  refine neg_nonneg.mpr (Real.log_nonpos (NonnegHomClass.apply_nonneg v _) ?_)
  exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
    (by simp) (map_one v)

theorem integerCost_nonneg (M : ℕ) (v : FinitePlace F) :
    0 ≤ Real.log ((v (M : F))⁻¹) / finrank ℚ F :=
  div_nonneg (integerLog_nonneg M v) (Nat.cast_nonneg _)

theorem integerCost_le (M : ℕ) (hM : 0 < M) (r : Finset (FinitePlace F)) :
    (∑ v ∈ r, Real.log ((v (M : F))⁻¹) / finrank ℚ F) ≤ Real.log M := by
  classical
  have hs := FinitePlace.hasFiniteMulSupport (show (M : F) ≠ 0 by exact_mod_cast hM.ne')
  let t := r ∪ hs.toFinset
  have ht : ∀ v : FinitePlace F, v ∉ t → v (M : F) = 1 := by
    intro v hv
    by_contra he
    exact hv (Finset.mem_union.mpr (Or.inr (hs.mem_toFinset.mpr he)))
  have cost := Q484.Local.finite_integer_binary_cost M hM.ne' t ht
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have heq : (∑ v ∈ t, Real.log ((v (M : F))⁻¹) / finrank ℚ F) = Real.log M := by
    rw [← Finset.sum_div, ← Finset.sum_div, div_right_comm] at cost
    simp only [Real.log_inv]
    rw [← Finset.sum_div]
    exact (div_left_inj₀ h2).mp cost
  exact (Finset.sum_le_sum_of_subset_of_nonneg (show r ⊆ t from Finset.subset_union_left)
    (fun v _ _ => integerCost_nonneg M v)).trans heq.le

end Q484.AddChange
