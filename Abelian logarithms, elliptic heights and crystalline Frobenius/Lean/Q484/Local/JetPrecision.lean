import Q484.Local.JetError
import Q484.Local.Monomial

namespace Q484.Local

variable {K ι σ : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]

/-- Lines 980–1018 with the Taylor order fixed before choosing a row.
The analytic inputs are uniform bounds on the jet coefficients and
convergence to the original chart. -/
theorem corrected_jet_precision
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L original correction lift : Matrix ι ι K)
    (coeff : ι → ι → (σ →₀ ℕ) → K) (z : σ → K)
    {r δ H c P C : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) (margin : r < δ)
    (ratio : r / δ ≤ (2 : ℝ) ^ (-c)) (hp : 0 ≤ P) (hc : 0 < c)
    (small : H ≤ P) (scale : 41 ≤ c * C)
    (keep : Finset (σ →₀ ℕ))
    (trunc : ∀ a : σ →₀ ℕ, (∑ k ∈ a.support, a k) ≤ ⌈C * P⌉₊ → a ∈ keep)
    (gauss : ∀ i j a, ‖coeff i j a‖ * δ ^ (∑ k ∈ a.support, a k) ≤ (2 : ℝ) ^ H)
    (series : ∀ i j, HasSum (fun a => coeff i j a *
      ∏ k ∈ a.support, z k ^ a k) (original i j)) :
    let sample : Matrix ι ι K := Matrix.of fun i j =>
      ∑ a ∈ keep, coeff i j a * ∏ k ∈ a.support, z k ^ a k
    (∀ i j, ‖(L - original + sample * (1 - correction) - lift) i j‖ ≤
      (2 : ℝ) ^ (-40 * P)) →
    ∀ i j, ‖(L - (sample * correction + lift)) i j‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  exact corrected_jet_error ultra L original correction lift coeff
    (fun a => ∏ k ∈ a.support, z k ^ a k) (fun a => ∑ k ∈ a.support, a k)
    ⌈C * P⌉₊ keep trunc (M := (2 : ℝ) ^ H) (by positivity) hr margin gauss
    (taylorMonomialBound z hz) series
    (taylorPrecision hr (hr.trans_lt margin) le_rfl ratio
      (taylorOrderBudget hp hc small scale))

end Q484.Local
