import Q484.Signed.SigmaKernelConstant

namespace Q484.Signed
open PowerSeries

theorem sigma_kernel_coefficient_mem {K : Type*} [Field K] [DecidableEq K]
    {E : WeierstrassCurve K} [E.IsElliptic]
    (kernel : AddSubgroup E.toAffine.Point) [Fintype kernel] [DecidablePred (· ∈ kernel)]
    (F : Subfield K) (l : K) (source target : PowerSeries K)
    (hl : l ∈ F) (hs : constantCoeff source ∈ F) (ht : constantCoeff target ∈ F)
    (hk : ∀ T : kernel, T ≠ 0 → sigmaPointX (T : E.toAffine.Point) ∈ F) :
    -(sigmaKernelConstant kernel l source target / (2*l)) ∈ F := by
  have h2 : (2 : K) ∈ F := by simp
  refine F.neg_mem (F.div_mem ?_ (F.mul_mem h2 hl))
  unfold sigmaKernelConstant
  exact F.sub_mem (F.add_mem (F.mul_mem (F.mul_mem (F.neg_mem h2) (F.pow_mem hl 2)) ht)
    (F.mul_mem (F.mul_mem h2 (by simp)) hs))
    (F.mul_mem h2 (F.sum_mem fun T hT => F.sub_mem hs (hk T (Finset.mem_erase.mp hT).1)))

end Q484.Signed
