import Q484.AddChange.Cost
import Q484.Local.JetEnvelope

namespace Q484.AddChange
open NumberField Q484.Local

variable {F I : Type*} [Field F] [NumberField F] [Fintype I] (x : I → F)

theorem joint_of_affine :
    jointEnvelope (fun z => ∃ i, x i = z) (affineHeight x) := by
  have he (v : AbsoluteValue F ℝ) : Real.exp (logSize x v) = size x v :=
    Real.exp_log (zero_lt_one.trans_le (one_le_size x v))
  refine ⟨fun v => logSize x v.1, fun v => logSize x v.1,
    fun v => logSize_nonneg x v.1, fun v => logSize_nonneg x v.1,
    ?_, ?_, cost_le_affineHeight x⟩
  · rintro v _ ⟨i,rfl⟩
    rw [he]
    exact le_size x v.1 i
  · rintro v _ ⟨i,rfl⟩
    rw [InfinitePlace.norm_embedding_eq, he]
    exact le_size x v.1 i

theorem affine_of_joint {H : ℝ} (hx : jointEnvelope (fun z => ∃ i, x i = z) H) :
    affineHeight x ≤ H := by
  classical
  obtain ⟨f,a,hf,ha,xf,xa,hc⟩ := hx
  have hb (v : AbsoluteValue F ℝ) (b : ℝ) (h : 0 ≤ b)
      (hv : ∀ i, v (x i) ≤ Real.exp b) : logSize x v ≤ b := by
    apply Real.exp_le_exp.mp
    rw [logSize, Real.exp_log (zero_lt_one.trans_le (one_le_size x v))]
    apply ciSup_le
    intro i
    cases i with
    | none => exact (map_one v).le.trans (Real.one_le_exp_iff.mpr h)
    | some i => exact hv i
  let s := (size_finite x).toFinset
  have hs (v : FinitePlace F) (hv : v ∉ s) : size x v.1 = 1 := by
    by_contra h
    exact hv ((Set.Finite.mem_toFinset _).mpr h)
  rw [← cost_eq_affineHeight x s hs]
  refine le_trans ?_ (hc s)
  unfold coefficientCost
  apply add_le_add
  · refine Finset.sum_le_sum fun v _ => div_le_div_of_nonneg_right ?_ (by positivity)
    exact hb v.1 (f v) (hf v) (fun i => xf v _ ⟨i,rfl⟩)
  · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply hb v.1 (a v) (ha v)
    intro i
    have hi := xa v _ ⟨i,rfl⟩
    rw [InfinitePlace.norm_embedding_eq] at hi
    exact hi

end Q484.AddChange
