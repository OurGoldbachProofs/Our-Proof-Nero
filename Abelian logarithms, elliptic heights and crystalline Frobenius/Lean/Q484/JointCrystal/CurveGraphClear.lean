import Q484.Criterion.CommonDenominator

namespace Q484.JointCrystal
open NumberField MvPolynomial

/-- The variables may be infinite. Only the finite family of supports
enters the choice of the common denominator. -/
theorem curveGraphClear {I J K : Type} [Field K] [NumberField K] [Finite J]
    (P : J → MvPolynomial I K) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∃ P' : J → MvPolynomial I (𝓞 K),
      ∀ j, MvPolynomial.map (algebraMap (𝓞 K) K) (P' j) =
        C (algebraMap (𝓞 K) K d) * P j := by
  classical
  letI := Fintype.ofFinite J
  obtain ⟨d, hd, h⟩ := Q484.Criterion.common_denominator
    (fun t : Σ j, ↥(P j).support => (P t.1).coeff t.2.val)
  choose a ha using h
  refine ⟨d, hd, fun j => ∑ e ∈ (P j).support.attach, monomial e.val (a ⟨j,e⟩), ?_⟩
  intro j
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum (P j), Finset.mul_sum, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro e _
  rw [MvPolynomial.map_monomial, ← ha ⟨j,e⟩]
  change monomial e.val (algebraMap (𝓞 K) K d * (P j).coeff e.val) =
    monomial 0 (algebraMap (𝓞 K) K d) * monomial e.val ((P j).coeff e.val)
  rw [monomial_mul_monomial, zero_add]

end Q484.JointCrystal
