import Q484.Criterion.Readout

namespace Q484.Readout

open Matrix MvPolynomial

/-- Evaluation of the cleared homogeneous expression in lines 1328–1334.
The determinant need not be a unit for this polynomial identity. -/
theorem aeval_readoutPoly {ι σ K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K] (f : MvPolynomial ι ℚ) (r : ℕ)
    (S : Matrix ι ι (MvPolynomial σ ℚ)) (v : ι → MvPolynomial σ ℚ) (y : σ → K) :
    aeval y (∑ d ∈ f.support, C (f.coeff d) * S.det ^ (r - d.sum (fun _ m => m)) *
      d.prod (fun i m => (-(S.adjugate *ᵥ v) i) ^ m)) =
    Q484.Criterion.readout (f.map (algebraMap ℚ K)) r
      (S.map (aeval y)) ((aeval y) ∘ v) := by
  have hdet : aeval y S.det = (S.map (aeval y)).det :=
    (aeval y : MvPolynomial σ ℚ →ₐ[ℚ] K).map_det S
  have hadj : S.adjugate.map (aeval y) = (S.map (aeval y)).adjugate :=
    (aeval y : MvPolynomial σ ℚ →ₐ[ℚ] K).map_adjugate S
  unfold Q484.Criterion.readout
  rw [support_map_of_injective f (algebraMap ℚ K).injective, ← hadj, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [map_mul, map_pow, aeval_C, coeff_map, hdet, Finsupp.prod,
    map_prod, map_neg, Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply,
    Function.comp_apply]

end Q484.Readout
