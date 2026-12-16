import Q484.ThetaPlace.SinglePresented
import Q484.OnePlaceFull.Size
namespace Q484.ThetaPlace
open Q484.TraceFull Q484.ExtensionsFull Q484.TraceNext Q484.Upper Q484.Criterion Q484.Tensor Q484.Smooth Q484.Scales
open Q484.Readout Real Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem singlePresentationSize {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) :
    ∀ᶠ j in atTop, ∀ {n m N s len power : ℕ} {η E z initial K C : ℝ}
      {target : Option ℝ} {sample : SliceArray n m N s ℂ},
      SinglePresented θ k d len (M j) (D j) η E z initial target power K C sample →
      0 < Fintype.card (sliceData n m N s) ∧
      ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N s)) ≤ (auxU k (M j):ℝ)/2 := by
  filter_upwards [paperSlice (floor_scale hm hd hr hl) hk hdim] with j dim
  intro n m N s len power η E z initial K C target sample h
  refine h (fun {n m N s} _ => 0 < Fintype.card (sliceData n m N s) ∧
    ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N s)) ≤ (auxU k (M j):ℝ)/2) ?_
  intros
  exact dim

#print axioms singlePresentationSize
end Q484.ThetaPlace
