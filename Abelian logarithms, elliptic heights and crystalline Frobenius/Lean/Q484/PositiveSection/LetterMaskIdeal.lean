import Q484.Smooth.Principal

namespace Q484.PositiveSection
open Q484.Smooth
open scoped NumberField

theorem letterMaskIdeal {K : Type*} [Field K] [NumberField K]
    {q : ℕ} (hq : 0 < q) {x : K} (hx : IsIntegral ℤ ((q : K) * x)) :
    IdealClears (Ideal.span {(q : 𝓞 K)}) x ∧
      Ideal.span {(q : 𝓞 K)} ≠ ⊥ ∧
      normalizedLogNorm (Ideal.span {(q : 𝓞 K)}) = Real.log (q : ℝ) :=
  ⟨idealClears_natCast hx, natCast_span_ne_bot hq, normalizedLogNorm_natCast q⟩

end Q484.PositiveSection
