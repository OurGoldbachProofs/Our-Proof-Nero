import Mathlib

namespace Q484.Signed

theorem lambdaUFD (p : ℕ) [Fact p.Prime] :
    UniqueFactorizationMonoid (PowerSeries ℤ_[p]) := inferInstance

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {f : R}

theorem lambdaPrime (hf : Irreducible f) : (Ideal.span {f}).IsPrime :=
  (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime

variable [IsNoetherianRing R]

theorem lambdaHeight (hf : Irreducible f) : (Ideal.span {f}).height = 1 :=
  Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf.ne_zero) hf.not_isUnit

theorem lambdaMaximal (hf : Irreducible f) :
    letI := lambdaPrime hf
    IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {f})) =
      Ideal.span {algebraMap R (Localization.AtPrime (Ideal.span {f})) f} := by
  letI := lambdaPrime hf
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]

theorem lambdaDVR (hf : Irreducible f) :
    letI := lambdaPrime hf
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {f})) := by
  letI := lambdaPrime hf
  have hn : Ideal.span {f} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hf.ne_zero
  have hnf := IsLocalization.AtPrime.not_isField R hn
    (Localization.AtPrime (Ideal.span {f}))
  apply ((IsDiscreteValuationRing.TFAE _ hnf).out 5 1).mp
  rw [lambdaMaximal hf]
  exact ⟨⟨_, rfl⟩⟩

theorem padic_lambda_prime {p : ℕ} [Fact p.Prime] {g : PowerSeries ℤ_[p]}
    (hg : Irreducible g) :
    (Ideal.span {g}).IsPrime ∧ (Ideal.span {g}).height = 1 ∧
      (letI := lambdaPrime hg
       IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {g}))) :=
  ⟨lambdaPrime hg, lambdaHeight hg, lambdaDVR hg⟩

noncomputable def lambdaNormalization (p : ℕ) [Fact p.Prime] :
    StrongNormalizationMonoid (PowerSeries ℤ_[p]) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

end Q484.Signed
