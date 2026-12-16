import Mathlib

namespace Q484.Crystal

theorem trace_jet {L U ι : Type*} [Field L] [AddCommGroup U] [Module L U]
    [Fintype ι] [LinearOrder ι] (K : Subfield L)
    (v : ι → U) (z : U) (c : ι → L) (hc : ∑ i, c i • v i = z)
    (jet : ι → U →ₗ[L] L) (hz : ∀ i, jet i z ∈ K)
    (hv : ∀ i j, jet i (v j) ∈ K) (upper : ∀ i j, i < j → jet i (v j) = 0)
    (diag : ∀ i, jet i (v i) ≠ 0) (i : ι) : c i ∈ K := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := congrArg (jet i) hc
    simp only [map_sum, map_smul, smul_eq_mul] at he
    rw [← Finset.add_sum_erase Finset.univ (fun j => c j * jet i (v j))
      (Finset.mem_univ i)] at he
    have hm : ∑ j ∈ Finset.univ.erase i, c j * jet i (v j) ∈ K := by
      apply K.sum_mem
      intro j hj
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
      · exact K.mul_mem (ih j h) (hv i j)
      · rw [upper i j h, mul_zero]
        exact K.zero_mem
    have hd := K.div_mem (K.sub_mem (hz i) hm) (hv i i)
    rw [← he, add_sub_cancel_right, mul_div_cancel_right₀ _ (diag i)] at hd
    exact hd

end Q484.Crystal
