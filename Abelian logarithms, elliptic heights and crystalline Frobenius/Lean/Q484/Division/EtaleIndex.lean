import Mathlib

namespace Q484.Division

open NumberField

variable {K D : Type*} [Field K] [Field D] [NumberField K] [NumberField D]
  [Algebra K D] (v : Ideal (𝓞 K)) [v.IsMaximal]
  (w : Ideal (𝓞 D)) [w.IsPrime] [w.LiesOver v]

/-- The unramified locus of the normalization gives index one in the
ideal-factorization convention used for the division-field bound. -/
theorem ramificationIdx_one_of_unramified
    (h : Algebra.IsUnramifiedAt (𝓞 K) w) : v.ramificationIdx' w = 1 := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v w (NeZero.ne v)]
  exact Ideal.ramificationIdx_eq_one w (𝓞 K)

/-- Formal étaleness of the map on local rings suffices. This also
applies when the localization at the upper prime is only essentially
of finite type over the lower local ring. -/
theorem ramificationIdx_one_of_formallyEtale
    (h : let := Localization.AtPrime.algebraOfLiesOver v w
         Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w)) :
    v.ramificationIdx' w = 1 := by
  let := Localization.AtPrime.algebraOfLiesOver v w
  have : Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w) := h
  exact ramificationIdx_one_of_unramified v w
    (Algebra.FormallyUnramified.comp (𝓞 K) (Localization.AtPrime v) (Localization.AtPrime w))

/-- Specialization to an étale algebra of local rings. -/
theorem ramificationIdx_one_of_etale
    (h : let := Localization.AtPrime.algebraOfLiesOver v w
         Algebra.Etale (Localization.AtPrime v) (Localization.AtPrime w)) :
    v.ramificationIdx' w = 1 := by
  let := Localization.AtPrime.algebraOfLiesOver v w
  have : Algebra.Etale (Localization.AtPrime v) (Localization.AtPrime w) := h
  exact ramificationIdx_one_of_formallyEtale v w
    (inferInstance : Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w))

end Q484.Division
