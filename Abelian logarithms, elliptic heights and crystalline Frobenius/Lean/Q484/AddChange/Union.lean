import Q484.Local.CoefficientHeight

namespace Q484.AddChange
open Q484.Local

/-- Add the local logarithmic bounds before taking the weighted cost.
Every finite partial sum uses the same set of finite places in each row. -/
theorem jointEnvelope_union {L X : Type*} [Field L] [NumberField L]
    {family : X → L → Prop} {H : ℝ}
    (h : ∀ x, jointEnvelope (family x) H) (T : Finset X) :
    jointEnvelope (fun z => ∃ x ∈ T, family x z) (T.card * H) := by
  classical
  unfold jointEnvelope at h
  choose f a hf ha hfin hinf hc using h
  refine ⟨fun v => ∑ x ∈ T, f x v, fun v => ∑ x ∈ T, a x v,
    fun v => Finset.sum_nonneg fun x _ => hf x v,
    fun v => Finset.sum_nonneg fun x _ => ha x v, ?_, ?_, ?_⟩
  · rintro v z ⟨x, hx, hz⟩
    exact (hfin x v z hz).trans (Real.exp_le_exp.mpr
      (Finset.single_le_sum (f := fun y => f y v) (fun y _ => hf y v) hx))
  · rintro v z ⟨x, hx, hz⟩
    exact (hinf x v z hz).trans (Real.exp_le_exp.mpr
      (Finset.single_le_sum (f := fun y => a y v) (fun y _ => ha y v) hx))
  intro s
  calc
    _ = ∑ x ∈ T, coefficientCost s (f x) (a x) := by
      simp only [coefficientCost, Finset.sum_div, Finset.mul_sum, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
    _ ≤ ∑ _x ∈ T, H := Finset.sum_le_sum fun x _ => hc x s
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Q484.AddChange
