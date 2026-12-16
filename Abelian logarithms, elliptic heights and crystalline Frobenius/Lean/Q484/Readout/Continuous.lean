import Q484.Readout.Functional

namespace Q484.Readout

open Matrix MvPolynomial

noncomputable def continuousRationalFunctional {σ : Type} [Fintype σ] {k : ℕ}
    (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (c : (Fin k → σ) → ℚ) : ((Fin k → σ) → K) →L[K] K :=
  (rationalFunctional K c).toContinuousLinearMap

theorem exists_continuous_rational_functional {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : MvPolynomial ι ℚ) (r : ℕ) (hr : f.totalDegree ≤ r) :
    ∃ c : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℚ,
      ∀ (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
      (τ : K) (U : Matrix ι ι K) (z : ι → K),
      continuousRationalFunctional K c (pureCoordinates _ (periodVector τ U z)) =
        U.det ^ r * aeval z f := by
  obtain ⟨c, hc⟩ := exists_rational_functional f r hr
  refine ⟨c, ?_⟩
  intro K _ _ _ τ U z
  exact hc K τ U z

end Q484.Readout
