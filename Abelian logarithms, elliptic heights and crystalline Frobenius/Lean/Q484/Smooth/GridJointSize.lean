import Q484.Smooth.GridDenNorm
import Q484.Smooth.SliceSize
import Q484.Smooth.StationSize

namespace Q484.Smooth
open scoped NumberField

theorem grid_joint_size {K I J T : Type*} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] {D E : Ideal (𝓞 K)} {n : ℕ} {a b c d : ℝ}
    (s : Finset T) (v : Fin n × Bool → T → K) (A : Fin n × Bool → T → Matrix I I K)
    (C : Fin n × Bool → Matrix I I K)
    (out : Matrix J I K) (input : Matrix I J K)
    (hD : D ≠ ⊥) (hE : E ≠ ⊥)
    (hv : ∀ t k, IdealClears D (v t k))
    (ha : ∀ t k, k ∈ s → ∀ i j, IdealClears E (A t k i j))
    (hc : ∀ t i j, IdealClears (D ^ 2) (C t i j))
    (ho : ∀ i j, IdealClears D (out i j))
    (hi : ∀ i j, IdealClears D (input i j))
    (hap : 0 ≤ a) (hbp : 0 ≤ b) (hcp : 0 ≤ c) (hdp : 0 ≤ d)
    (hv' : ∀ t k (τ : K →+* ℂ), ‖τ (v t k)‖ ≤ a)
    (ha' : ∀ t k, k ∈ s → ∀ (τ : K →+* ℂ) i j, ‖τ (A t k i j)‖ ≤ b)
    (hc' : ∀ t (τ : K →+* ℂ) i j, ‖τ (C t i j)‖ ≤ c)
    (ho' : ∀ (τ : K →+* ℂ) i j, ‖τ (out i j)‖ ≤ d)
    (hi' : ∀ (τ : K →+* ℂ) i j, ‖τ (input i j)‖ ≤ d) :
    let f := sliceK ((fun t => ∑ k ∈ s, v t k • A t k) + C) word out input
    ∃ F : Ideal (𝓞 K), F ≠ ⊥ ∧
      normalizedLogNorm F = 2 * normalizedLogNorm D +
        n * (2 * normalizedLogNorm D + normalizedLogNorm E) ∧
      (∀ x, IdealClears F (f x)) ∧
      ∀ (τ : K →+* ℂ) x, ‖τ (f x)‖ ≤
        (Fintype.card I : ℝ)^(n+1) * d^2 * ((s.card : ℝ) * (a*b) + c)^n := by
  intro f
  refine ⟨D * ((D^2 * E)^n * D), ?_, grid_den_norm D E n hD hE,
    grid_common_den s v A C out input hv ha hc ho hi, ?_⟩
  · exact mul_ne_zero hD (mul_ne_zero (pow_ne_zero n (mul_ne_zero (pow_ne_zero 2 hD) hE)) hD)
  · intro τ x
    simpa only [word_length] using sliceK_size
      ((fun t => ∑ k ∈ s, v t k • A t k) + C) word out input τ hdp
      (by positivity : 0 ≤ (s.card : ℝ) * (a*b) + c)
      (fun t => stationSize τ s (v t) (A t) (C t) (fun k _ => hv' t k τ)
        (fun k hk => ha' t k hk τ) (hc' t τ)) (ho' τ) (hi' τ) x

end Q484.Smooth
