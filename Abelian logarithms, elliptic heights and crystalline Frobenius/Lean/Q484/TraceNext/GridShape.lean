import Q484.TraceNext.DimensionActual
import Q484.TraceNext.DimensionUniform
import Q484.TraceNext.DimensionCast
import Q484.TraceNext.RankUniform
import Q484.TraceNext.RankWidth

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Q484.Smooth Real Filter Asymptotics
set_option maxHeartbeats 2200000

/-- Physical dimensions before paying for the padding. The mode and
coset index is recorded by its actual cardinality. -/
def GridShape (b level D k H m N s A I C : ℕ) (η β : ℝ) : Prop :=
  let U := auxU k level
  let R := smoothR level
  0 < H ∧ 0 < A ∧ 0 < I ∧ C = H ∧ N = level^k ∧ s = gridS k level ∧
  ∃ (n w : ℕ) (x : Fin w → Fin b → ℤ) (t volume : ℝ),
    0 < w ∧ w ≤ b ∧ (∀ j, x j ≠ 0) ∧ 0 ≤ t ∧ 0 < volume ∧
    (D:ℝ) ^ (η + t * (w:ℝ)) * (∏ j, ‖x j‖) ≤ volume ∧
    m = b*n ∧ 1 ≤ (n:ℝ) ∧ m ≤ U ∧
    log (H:ℝ) ≤ (n:ℝ) * (β * log R) ∧
    let Q := ((∏ j, sideMultiplier (fun l => ‖x l‖) (D:ℝ) t η j : ℕ) : ℝ)
    (I:ℝ) = (⌈volume / Q⌉₊ : ℝ)^n ∧
    (A:ℝ) = ((N:ℝ)^b * Q / volume)^n

theorem shapeBudget {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (b : ℕ) (β : ℝ) :
    ∃ δ g : ℕ → ℝ,
      (∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => (auxU k (M i):ℝ)^(-c))) ∧
      Tendsto g atTop atTop ∧
      ∀ᶠ i in atTop, ∀ H m N s A I C : ℕ, GridShape b (M i) (D i) k H m N s A I C η β →
      0 < A ∧ 0 < I ∧ 0 < C ∧
      logb 2 ((A:ℝ)*I*C) ≤ ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H m N s)) + δ i ∧
      g i ≤ (((m*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 C) / logb 2 (auxU k (M i)) := by
  obtain ⟨δ,g,hδ,hg,run⟩ := actual_rectangular_dimensions h hk hη b β
  refine ⟨δ,g,hδ,hg,?_⟩
  filter_upwards [run] with i run
  intro H m N s A I C shape
  obtain ⟨hH,hA,hI,rfl,rfl,rfl,n,w,x,t,v,hw,hwb,hx,ht,hv,hb,rfl,hn,hmU,hc,hrep,hcount⟩ := shape
  refine ⟨hA,hI,hH,?_⟩
  rw [hrep,hcount]
  exact run x hw hwb hx ht hv hb hn (Nat.cast_le.mpr hmU) hH hc

#print axioms shapeBudget
end Q484.TraceNext
