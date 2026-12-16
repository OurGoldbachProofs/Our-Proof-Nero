import Q484.Mixed.FiniteWeight
import Q484.Mixed.ArchWeight
import Q484.Mixed.ClearUnit
import Q484.Local.PlaceProduct

namespace Q484.Mixed
open NumberField Module

theorem global_weight_bound {K : Type*} [Field K] [NumberField K] (a : Kˣ) :
    ∃ B : ℝ, ∀ (F : Type*) [Field F] [NumberField F] [Algebra K F]
      (s : Finset (FinitePlace F)),
      (∑ v ∈ s, 1 / (finrank ℚ F : ℝ) * |Real.log (v (algebraMap K F (a : K)))|) +
      (∑ v : InfinitePlace F, (v.mult : ℝ) / finrank ℚ F *
        |Real.log (v (algebraMap K F (a : K)))|) ≤ B := by
  classical
  obtain ⟨M, hp, ha, hi⟩ := clearUnit a
  obtain ⟨C, hc⟩ := arch_weight_bound a
  refine ⟨Real.log M + C, ?_⟩
  intro F _ _ _ s
  refine add_le_add ?_ (hc F)
  have hn : (M : F) ≠ 0 := by exact_mod_cast hp.ne'
  have hs : (Function.mulSupport (fun v : FinitePlace F => v (M : F))).Finite :=
    FinitePlace.hasFiniteMulSupport hn
  let t := s ∪ hs.toFinset
  have ht : ∀ v : FinitePlace F, v ∉ t → v (M : F) = 1 := by
    intro v hv
    by_contra he
    exact hv (Finset.mem_union.mpr (Or.inr (hs.mem_toFinset.mpr he)))
  have cost := Q484.Local.finite_integer_binary_cost (K := F) M hp.ne' t ht
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have heq : (∑ v ∈ t, -Real.log (v (M : F)) / finrank ℚ F) = Real.log M := by
    rw [← Finset.sum_div, ← Finset.sum_div, div_right_comm] at cost
    rw [← Finset.sum_div]
    exact (div_left_inj₀ h2).mp cost
  rw [← heq]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (show s ⊆ t from Finset.subset_union_left) (fun _ _ _ => by positivity)) ?_
  apply Finset.sum_le_sum
  intro v _
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (finite_weight_bound a M hp ha hi v) (by positivity)

end Q484.Mixed
