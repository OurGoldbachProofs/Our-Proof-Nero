import Mathlib

namespace Q484.Readout

open MvPolynomial

/-- Lines 1328–1334. Clearing the denominator gives degree n*r even
when some of the substituted polynomials vanish. -/
theorem substitution_homogeneous {ι σ : Type*} (f : MvPolynomial ι ℚ)
    (r n : ℕ) (D : MvPolynomial σ ℚ) (V : ι → MvPolynomial σ ℚ)
    (hr : f.totalDegree ≤ r) (hD : D.IsHomogeneous n)
    (hV : ∀ i, (V i).IsHomogeneous n) :
    (∑ d ∈ f.support, C (f.coeff d) * D ^ (r - d.sum (fun _ m => m)) *
      d.prod (fun i m => V i ^ m)).IsHomogeneous (n * r) := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have h : d.sum (fun _ m => m) ≤ r :=
    le_trans (Finset.le_sup (f := fun e : ι →₀ ℕ => e.sum (fun _ m => m)) hd) hr
  have hp : (d.prod (fun i m => V i ^ m)).IsHomogeneous
      (n * d.sum (fun _ m => m)) := by
    simp only [Finsupp.sum, Finsupp.prod, Finset.mul_sum]
    exact IsHomogeneous.prod d.support (fun i => V i ^ d i) (fun i => n * d i)
      (fun i _ => (hV i).pow (d i))
  have ht := ((hD.pow (r - d.sum (fun _ m => m))).C_mul (f.coeff d)).mul hp
  rw [← Nat.mul_add, Nat.sub_add_cancel h] at ht
  exact ht

end Q484.Readout
