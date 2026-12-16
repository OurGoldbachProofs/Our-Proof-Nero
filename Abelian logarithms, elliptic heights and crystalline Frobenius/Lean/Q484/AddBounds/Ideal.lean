import Mathlib

namespace Q484.AddBounds

/-- §3.2, lines 895–897. Choose polynomial coefficients on the affine graph
before evaluating at any of its points. -/
theorem ideal_polynomial_representation {K R ι I : Type*}
    [Field K] [CommRing R] [Algebra K R] [Fintype I]
    (X : ι → R) (hX : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (g : I → R) (f : R) (hf : f ∈ Ideal.span (Set.range g)) :
    ∃ P : I → MvPolynomial ι K, f = ∑ i, MvPolynomial.aeval X (P i) * g i := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  choose P hP using fun i => hX (c i)
  refine ⟨P, ?_⟩
  simp only [hP]
  exact hc.symm

end Q484.AddBounds
