import Q484.Perimeter.GridSharp
import Q484.Tensor.ProbePlanarData

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Real
open scoped Classical
noncomputable section

/- Specializing the existing mesh sample interface at zero probe mass and
zero slack gives the original fixed-port network. Its correction cost is A. -/
set_option maxHeartbeats 1600000 in
theorem fixedPortsGridSharp {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (hs : ∀ R a, (P R a).sites = (P 0 a).sites)
    (hm : ∀ R a, (P R a).m = (P 0 a).m)
    (hn : ∀ a, (P 0 a).sites.Nonempty) (hxi : Function.Injective x)
    {b q : ℕ} {ε M A L : ℝ} (hq : 0 < q) (he : 0 ≤ ε)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    let a := log (1+3*ε) / log 2
    let c := (b : ℝ) / (b + (q : ℝ))
    a+c ≤ 2/3 →
    (∀ l u : ℝ, a < l → c < u → l+u < 1 →
      ProbePlanarSamples P x origin b q ε M (M+A) L 0 0 l u) →
    (∑ e, (log ((P 0 e).m : ℝ) / log 2) * δ (x '' ↑(P 0 e).sites)) ≤
      M + (a+c)*A + L*patternEntropy (a+c) := by
  intro a c hr samples
  have ha : 0 ≤ a := div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))
    (log_nonneg (by norm_num))
  have hc : 0 ≤ c := by unfold c; positivity
  refine planarGridSharp _ M A L a c hM hA hL ha hc hr ?_
  intro l u hl hu hlu
  refine ⟨⟨r,J,P,hs,hm,x,hxi,origin,hn,?_,b,q,ε,hq,he,hl,hu,?_⟩⟩
  · simp only [Finset.coe_image]
  · have h := samples l u hl hu hlu
    unfold ProbePlanarSamples at h
    simpa only [add_zero, mul_zero, add_sub_cancel_left] using h

end
end Q484.Perimeter
