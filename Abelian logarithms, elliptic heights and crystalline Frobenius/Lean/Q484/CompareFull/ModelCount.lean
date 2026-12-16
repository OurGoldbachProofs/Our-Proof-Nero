import Q484.CompareFull.ModelAt
import Q484.CompareFull.Four
namespace Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
open Q484.OneEquation
theorem modelCount {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (e₁ : ℕ) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c K₀ C₀ : ℝ)
    (η : ℝ) (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (a : ℕ) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+3 ≤ z) {c₀ : ℕ} (hc₀ : 0 < c₀)
    {b : ℕ → ℝ} (hb : ∀ᶠ i in atTop, 1 ≤ b i)
    (hlog : (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i))) :
    ∀ᶠ i in atTop,
    ∀ [NeZero (M i ^ k)] {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
      [Algebra L K] [IsScalarTower ℚ L K] [Fintype (K ≃ₐ[L] K)]
      (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i^k)))
      (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (M i^k)))ˣ)
      (w : Fin d → ℂ),
      S.index = M i → sampledBounds (fun x => ∏ r, w (x r)) (M i) a (M i^k) S →
      ModelAt L K k d (M i) (D i) e₁ power c₀ E K₀ C₀ u T A C S g w →
      ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
        γ ≠ 1 ∧ moving (m := M i) S g w (D i) η γ)).card : ℝ) <
          D i ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) ∧
      ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
        γ ≠ 1 ∧ Four (relabelGroup (g γ) S) (D i) (b i) (M i) (fun a => ∏ r, w (a r)))).card : ℝ) <
          D i ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by
  filter_upwards [modelAt_shift (floor_scale hm hd hr hl) hk hdim hc₀ A u hu,
    shift_count hm hd hr hl hk hdim e₁ z targets data ext flux seed power E c K₀ C₀ η hη
      hz hE hc hzc hC₀ a (u+1) T A C hT (by linarith) (by linarith),
    shift_count hm hd hr hl hk hdim e₁ z targets data ext flux seed power E c K₀ C₀ (1/2)
      (by norm_num) hz hE hc hzc hC₀ a (u+1) T A C hT (by linarith) (by linarith),
    fourBoth hm hd hr hl hk hdim hb hlog 1] with i build count half tests
  intro nz L K _ _ _ _ _ _ _ S g w idx hs source
  have shift := build idx source
  refine ⟨count S g w idx hs shift, ?_⟩
  refine lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card ?_)) (half S g w idx hs shift)
  intro γ hγ
  obtain ⟨hmem,hne,ht⟩ := Finset.mem_filter.mp hγ
  exact Finset.mem_filter.mpr ⟨hmem,hne,(tests _ _ ht).1⟩

#print axioms modelCount
end Q484.CompareFull
