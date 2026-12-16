import Q484.TraceNext.Presented
import Q484.OnePlaceFull.Weight
namespace Q484.OnePlaceFull
open Q484.TraceFull Q484.ExtensionsFull Q484.TraceNext Q484.Upper Q484.Criterion Q484.Tensor Q484.Smooth Q484.Scales
open Q484.Readout Real Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem presentationSize {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) :
    ∀ᶠ j in atTop, ∀ {n m N s len power : ℕ} {η E z initial K C : ℝ}
      {target : Option ℝ} {sample : SliceArray n m N s ℂ},
      Presented k d len (M j) (D j) η E z initial target power K C sample →
      0 < Fintype.card (sliceData n m N s) ∧
      ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N s)) ≤ (auxU k (M j):ℝ)/2 := by
  filter_upwards [paperSlice (floor_scale hm hd hr hl) hk hdim] with j dim
  intro n m N s len power η E z initial K C target sample h
  refine h (fun {n m N s} _ => 0 < Fintype.card (sliceData n m N s) ∧
    ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N s)) ≤ (auxU k (M j):ℝ)/2) ?_
  intros
  exact dim

theorem fixedRepresentativesEventually (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1)
    {M : ℕ → ℕ} (hm : Tendsto M atTop atTop) :
    ∀ᶠ j in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra B F] [FiniteDimensional B F],
      (∀ σ ∈ fixedSet B F, conjEmbedding σ ∉ fixedSet B F) ∧
      smoothR (M j) ^ (-(1:ℝ)) * (Module.finrank ℚ F : ℝ) ≤
        2 * ((fixedSet B F).card : ℝ) := by
  have hx : star (algebraMap B ℂ imag) ≠ algebraMap B ℂ imag := by
    have h : algebraMap B ℂ imag ^ 2 = Complex.I ^ 2 := by
      rw [← map_pow, himag, map_neg, map_one, Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;>
      rw [h] <;> intro he <;> have := congrArg Complex.im he <;> norm_num at this
  filter_upwards [(smooth_top.comp hm).eventually
    (eventually_ge_atTop (max 1 (Module.finrank ℚ B : ℝ)))] with j hj
  intro F _ _ _ _
  apply fixed_weight imag hx
  obtain ⟨ha,hb⟩ := max_le_iff.mp (show max 1 (Module.finrank ℚ B : ℝ) ≤ smoothR (M j) from hj)
  rw [Real.rpow_neg_one, inv_mul_le_iff₀ (zero_lt_one.trans_le ha)]
  linarith

#print axioms presentationSize
#print axioms fixedRepresentativesEventually
end Q484.OnePlaceFull


