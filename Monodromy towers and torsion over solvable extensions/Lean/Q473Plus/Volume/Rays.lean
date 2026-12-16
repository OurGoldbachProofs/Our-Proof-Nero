import Mathlib

namespace Q473Plus.Volume

variable {ι κ V : Type*} [AddCommGroup V] [Module ℚ V]

/-- On a cone where each cutting form has a weak sign, the common zero
set contains every generator of a positive combination that it contains. -/
theorem positive_combination_face (s : Finset ι) (v : ι → V) (c : ι → ℚ)
    (forms : κ → V →ₗ[ℚ] ℚ) (hc : ∀ i ∈ s, 0 < c i)
    (hsign : ∀ k, (∀ i ∈ s, 0 ≤ forms k (v i)) ∨
      (∀ i ∈ s, forms k (v i) ≤ 0))
    (hz : ∀ k, forms k (∑ i ∈ s, c i • v i) = 0) :
    ∀ i ∈ s, ∀ k, forms k (v i) = 0 := by
  intro i hi k
  have h := hz k
  simp only [map_sum, map_smul, smul_eq_mul] at h
  apply (mul_eq_zero.mp (show c i * forms k (v i) = 0 from ?_)).resolve_left (hc i hi).ne'
  rcases hsign k with hp | hn
  · exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (hc j hj).le (hp j hj))).mp h i hi
  · have hneg : ∑ j ∈ s, -(c j * forms k (v j)) = 0 := by
      rw [Finset.sum_neg_distrib, h, neg_zero]
    exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (hc j hj).le (hn j hj)))).mp hneg i hi)

/-- The correction on the normal cover consumes precisely the regularity
margin when the ramification index equals the local monodromy order. -/
theorem normal_cover_correction (m order : ℚ) (ho : 0 < order) :
    m * (order / order) = m := by
  rw [div_self ho.ne', mul_one]

/-- The contribution is measured per logarithmic generator before
multiplying by the pluricanonical degree. -/
theorem extension_vanishing (m ε length e order : ℚ)
    (finiteRay : Prop) [Decidable finiteRay]
    (hm : 0 ≤ m) (hε : 0 ≤ ε) (hl : 0 ≤ length) (he : 1 ≤ e)
    (ho : 0 < order) :
    m ≤ m * (ε * e * length +
      (if ε * length < 1 ∧ finiteRay then e / order else 0) +
      (if ε * length < 1 ∧
        (if finiteRay then e < order else ε * e * length < 1)
       then e else 0)) := by
  have he0 : 0 ≤ e := le_trans zero_le_one he
  have hbase : 0 ≤ ε * e * length := by positivity
  apply le_mul_of_one_le_right hm
  by_cases hs : ε * length < 1
  · by_cases hf : finiteRay
    · simp only [hs, hf, and_self, if_true, true_and]
      have hdiv := div_nonneg he0 ho.le
      split
      · exact he.trans (le_add_of_nonneg_left (add_nonneg hbase hdiv))
      · rename_i h
        rw [add_zero]
        exact ((one_le_div ho).mpr (le_of_not_gt h)).trans
          (le_add_of_nonneg_left hbase)
    · simp only [hs, hf, true_and, if_false, add_zero]
      split
      · exact he.trans (le_add_of_nonneg_left hbase)
      · rename_i h
        simpa only [add_zero] using le_of_not_gt h
  · simp only [hs, false_and, if_false, add_zero]
    rw [mul_right_comm]
    exact (le_of_not_gt hs).trans (le_mul_of_one_le_right (mul_nonneg hε hl) he)

end Q473Plus.Volume
