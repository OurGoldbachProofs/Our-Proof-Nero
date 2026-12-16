import Mathlib

namespace Q484.Height
open WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type*) [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]

/-- Take the complex model over the chosen geometric field. -/
noncomputable def complexPointEmbedding :
    Point (W.baseChange L) →+ Point ((W.baseChange L).baseChange ℂ) :=
  Point.baseChange (W' := W.baseChange L) L ℂ

theorem complexPointEmbedding_injective :
    Function.Injective (complexPointEmbedding W L) := by
  refine (injective_iff_map_eq_zero (complexPointEmbedding W L)).mpr ?_
  intro P h
  cases P with
  | zero => rfl
  | some x y hxy => cases h

end Q484.Height
