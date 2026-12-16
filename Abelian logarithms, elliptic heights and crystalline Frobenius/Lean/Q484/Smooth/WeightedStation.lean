import Q484.Smooth.WeightRound
import Q484.Smooth.WeightedError

namespace Q484.Smooth
open scoped NumberField

theorem weighted_station_round {K I S T : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (s : Finset T) (w : S → T → ℂ) (D : S → T → Matrix I I ℂ)
    (A : S → T → Matrix I I K) {δ B : ℝ}
    (hw : ∀ t k, ‖w t k‖ ≤ 1)
    (hd : ∀ t k, k ∈ s → ∀ i j, ‖D t k i j - σ (A t k i j)‖ ≤ δ)
    (ha : ∀ t k, k ∈ s → ∀ i j, ‖σ (A t k i j)‖ ≤ B) :
    ∃ v : S → T → K,
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t k)) ∧
      (∀ t k (τ : K →+* ℂ), ‖τ (v t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
      (∀ t i j, ‖(∑ k ∈ s, w t k • D t k) i j -
        σ ((∑ k ∈ s, v t k • A t k) i j)‖ ≤
        (s.card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B)) := by
  obtain ⟨v,hv⟩ := gaussianDyadicRoundWeights σ ii hii bits w hw
  refine ⟨v,fun t k => (hv t k).1, fun t k => (hv t k).2.2, ?_⟩
  intro t i j
  have h := weighted_error s (w t) (fun k => σ (v t k)) (D t)
    (fun k => (A t k).map σ) (fun k _ => hw t k)
    (fun k _ => (norm_sub_rev _ _).le.trans (hv t k).2.1) (hd t) (ha t) i j
  simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_sum, map_mul] using h

end Q484.Smooth
