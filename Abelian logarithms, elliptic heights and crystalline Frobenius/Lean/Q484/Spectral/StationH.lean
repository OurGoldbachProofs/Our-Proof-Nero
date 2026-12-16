import Q484.Spectral.AssignedFromSystems
import Q484.Spectral.StationHull
import Q484.Spectral.SystemZero
import Q484.Spectral.Nonnegative

namespace Q484.Spectral
open Real
open scoped Classical

theorem extendTensor_ne_zero {s d t : ℕ} {V : SiteTensor s d t} (hv : V ≠ 0) :
    extendTensor V ≠ 0 := by
  intro he
  apply hv
  funext y
  let x : ∀ i, extendedBasis s d t i
    | .inl j => y j
    | .inr _ => ()
  exact congrFun he x

theorem stationExtensionH {s d t : ℕ} {U : ℝ} (hs : 0 < s) (hu : 8 ≤ U)
    (hsize : (s : ℝ) ≤ U) (S : Set (ℝ × ℝ)) (h0 : (0,0) ∈ S) (h1 : (1,0) ∈ S)
    (Δ : Set (ℝ × ℝ) → ℝ) (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B)
    (hΔ : 0 < Δ S) (G : OrdinarySystem (ChainSites s)) (E : OrdinarySystem (ExtendedSites s))
    (extend : ∀ V : SiteTensor s d t, V ≠ 0 →
      Δ (S ∪ Set.range (fun i : Fin s => (stationAbscissa s U (i.val + 1), (0 : ℝ)))) *
        (log (E.value (extendedBasis s d t) (extendTensor V)) / log 2) =
      Δ S * (log (G.value (siteBasis s d t) V) / log 2)) :
    ∀ V, E.value (extendedBasis s d t) (extendTensor V) = G.value (siteBasis s d t) V := by
  intro V
  by_cases hv : V = 0
  · subst V
    change E.value (extendedBasis s d t) 0 = G.value (siteBasis s d t) 0
    rw [E.zero, G.zero]
  have he := extend V hv
  rw [stationHull_scale hs hu hsize S h0 h1 Δ hull] at he
  have hl := mul_left_cancel₀ hΔ.ne' he
  have hlog : log (E.value (extendedBasis s d t) (extendTensor V)) =
      log (G.value (siteBasis s d t) V) := by
    have h := congrArg (fun u : ℝ => u * log 2) hl
    simpa only [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using h
  have hp := ordinary_one_le V hv (G.value (siteBasis s d t)) (G.value (fun _ => Unit))
    (G.mono _ _) G.unit
  have hq := ordinary_one_le (extendTensor V) (extendTensor_ne_zero hv)
    (E.value (extendedBasis s d t)) (E.value (fun _ => Unit)) (E.mono _ _) E.unit
  have h := congrArg Real.exp hlog
  rwa [Real.exp_log (zero_lt_one.trans_le hq), Real.exp_log (zero_lt_one.trans_le hp)] at h

end Q484.Spectral
