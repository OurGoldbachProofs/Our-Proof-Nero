import Q484.Spectral.Cost
import Q484.Spectral.Error
import Q484.Spectral.Obstruction

namespace Q484.Spectral

/-- §13, numerical part of the chain argument. The realization of the
network supplies the edge costs and the interpolation bound. ATG
Theorem 1.1 supplies the displayed lower comparison for each eligible
nonzero rounded tensor. These tensor-level interfaces remain separate. -/
theorem chainObstruction {ι : Type*} (s : Finset ι) (cost u len : ι → ℝ)
    (C H γ ε scale data ideal δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (t z A B overhead r tol m q Dhalf : ℝ)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (he : r ≤ tol)
    (hm : 0 < m) (hD : 0 < Dhalf) (hq : m * Dhalf ≤ q)
    (interp : z ≤ t * (∑ i ∈ s, cost i) + overhead)
    (atg : (1 - (Real.log (1 + 3*r) / Real.log 2 + m/(m+q))) * (t*ideal) - z ≤
      (Real.log (1 + 3*r) / Real.log 2 + m/(m+q)) * A + B)
    (size : 0 ≤ t * ideal + A)
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) * (t * ideal + A) ≤ 1)
    (budget : 1 + B + overhead < t * γ / 2) : False := by
  have saved := chainCostSaving s cost u len C H γ ε hstep hu hlen scale data
    ideal δ hγ hdim hgap hideal hslack
  refine obstructionOfBounds (t * ideal) z _ A B overhead t γ _ ?_ atg size
    (add_le_add (alpha_le r tol hr he) (beta_le m q Dhalf hm hD hq)) small budget
  linarith only [interp, mul_le_mul_of_nonneg_left saved ht]

end Q484.Spectral
