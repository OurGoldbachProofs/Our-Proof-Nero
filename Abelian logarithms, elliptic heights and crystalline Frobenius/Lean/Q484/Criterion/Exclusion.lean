import Q484.Criterion.OneEquation
import Q484.Spectral.TraceBridge
import Q484.Spectral.Integration

namespace Q484.Criterion

open NumberField Q484.Spectral

/-- The exclusion argument for a fixed candidate trace and a fixed chain.
The required geometric bridge is the interpolation estimate for a corrected
family of kernel approximants. The original approximation, local
congruences and ATG comparison are explicit separate inputs. -/
theorem exclusion {E I K F J A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Field K]
    [Field F] [NumberField F] [Fintype J]
    (fp : K) (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ)
    (d f : I → ℂ) (Z : I → E) (a : I) (radius : ℝ)
    (Y rounded : J → ℝ) (X : J → F) (j : J) (hj : Y j = 1)
    (q : ℕ) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (congruent : fp = 0 → ∀ M : Ideal (RingOfIntegers F), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set F) (X j))
    (err : ∑ i, (Y i - (Algebra.trace ℚ F (X i) : ℝ) - rounded i)^2 < 1)
    (s : Finset A) (cost u len : A → ℝ) (C H γ ε scale data ideal δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (t z B₁ B₂ overhead r tol m Dhalf : ℝ)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (he : r ≤ tol)
    (hm : 0 < m) (hD : 0 < Dhalf) (hq' : m * Dhalf ≤ q)
    (interp : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖transformedSample d f Z a i - y i‖ ≤ radius) →
      z ≤ t * (∑ i ∈ s, cost i) + overhead)
    (atg : rounded ≠ 0 →
      (1 - (Real.log (1 + 3*r) / Real.log 2 + m/(m+q))) * (t*ideal) - z ≤
      (Real.log (1 + 3*r) / Real.log 2 + m/(m+q)) * B₁ + B₂)
    (size : 0 ≤ t * ideal + B₁)
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) * (t * ideal + B₁) ≤ 1)
    (budget : 1 + B₂ + overhead < t * γ / 2) :
    fp = 0 → W ⊓ LinearMap.ker Φ.toLinearMap < W →
      (∀ i, ∃ z ∈ W ⊓ LinearMap.ker Φ.toLinearMap,
        ‖transformedSample d f Z a i - z‖ ≤ radius) → False := by
  intro hz hlt hclose
  choose y hy hyerr using hclose
  have hn := traceRoundedNonzero Y rounded X j hj q hq R frac (congruent hz) err
  exact chainObstruction s cost u len C H γ ε scale data ideal δ
    hstep hu hlen hγ hdim hgap hideal hslack t z B₁ B₂ overhead r tol m q Dhalf
    ht hr he hm hD hq' (interp hlt y (fun i => (hy i).1) (fun i => (hy i).2) hyerr)
    (atg hn) size small budget

end Q484.Criterion
