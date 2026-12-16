import Q484.Tensor.Cartesian

namespace Q484.Tensor

variable {F K I J : Type*} [Field F] [Field K] [DecidableEq J]

theorem mapSampleBasis (f : F →+* K) (s : Finset J) (v : J → F) (j : J) (x : F) :
    f ((Lagrange.basis s v j).eval x) =
      (Lagrange.basis s (fun k => f (v k)) j).eval (f x) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    map_prod, map_mul, map_inv₀, map_sub]

variable [Fintype I] [DecidableEq I]

/-- Lines 801–809. Nodes and target lie in the smaller field, while the
polynomials can have arbitrary coefficients in the larger field. -/
theorem sampleFieldGrid {t d : ℕ} (f : F →+* K) (p : Fin t → MvPolynomial I K)
    (hp : ∀ r, (p r).totalDegree ≤ d) (x : I → F)
    (v : I → Fin (t * d + 1) → F) (hv : ∀ i, Function.Injective (v i)) :
    (∏ r, MvPolynomial.eval (fun i => f (x i)) (p r)) =
      ∑ j : I → Fin (t * d + 1),
        (∏ r, MvPolynomial.eval (fun i => f (v i (j i))) (p r)) *
          f (∏ i, (Lagrange.basis Finset.univ (v i) (j i)).eval (x i)) := by
  have hinj : ∀ i, Function.Injective (fun k => f (v i k)) :=
    fun i => f.injective.comp (hv i)
  simp only [map_prod, mapSampleBasis]
  exact sampleCartesianGrid p hp (fun i => f (x i)) (fun i k => f (v i k)) hinj

end Q484.Tensor
