import Q484.Local.CoefficientHeight

open NumberField Module Q484.Local
namespace Q484.AddChange

theorem globalArch {L X : Type*} [Field L] [NumberField L]
    {family : X → L → Prop} {H : ℝ} (h : ∀ x, jointEnvelope (family x) H)
    (x : X) (z : L) (hz : family x z) (τ : L →+* ℂ) :
    ‖τ z‖ ≤ Real.exp ((finrank ℚ L : ℝ) * H) := by
  classical
  obtain ⟨f, a, _, ha, _, harch, hc⟩ := h x
  let v := InfinitePlace.mk τ
  have hd : 0 < (finrank ℚ L : ℝ) := by
    exact_mod_cast (show 0 < finrank ℚ L from Module.finrank_pos)
  have hm : (1 : ℝ) ≤ v.mult := by
    rw [InfinitePlace.mult]
    split <;> norm_num
  have hs := hc ∅
  simp only [coefficientCost, Finset.sum_empty, zero_add] at hs
  have hv : (v.mult : ℝ) / finrank ℚ L * a v ≤ H := by
    refine le_trans ?_ hs
    exact Finset.single_le_sum
      (f := fun w : InfinitePlace L => (w.mult : ℝ) / finrank ℚ L * a w)
      (fun w _ => mul_nonneg (by positivity) (ha w)) (Finset.mem_univ v)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm H] at hv
  have he := harch v z hz
  rw [InfinitePlace.norm_embedding_eq] at he
  exact he.trans (Real.exp_le_exp.mpr ((le_mul_of_one_le_left (ha v) hm).trans hv))

end Q484.AddChange
