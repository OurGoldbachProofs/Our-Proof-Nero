import Mathlib

namespace Q484.Rank

open MvPolynomial

variable {σ τ K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Polynomial pullback in the vector extension argument, including empty parameters. -/
theorem generic_image_zero_iff (F : τ → MvPolynomial σ K) {x : σ → L}
    (hx : AlgebraicIndependent K x) (p : MvPolynomial τ K) :
    aeval (fun i => aeval x (F i)) p = 0 ↔ aeval F p = 0 := by
  rw [← MvPolynomial.comp_aeval_apply F (aeval x) p]
  constructor
  · intro h
    apply hx
    rw [map_zero]
    exact h
  · intro h
    rw [h, map_zero]

/-- The relations at a generic parameter are precisely those on the entire image. -/
theorem generic_image_vanishing_iff [Infinite K] (F : τ → MvPolynomial σ K)
    {x : σ → L} (hx : AlgebraicIndependent K x) (p : MvPolynomial τ K) :
    aeval (fun i => aeval x (F i)) p = 0 ↔
      ∀ y : σ → K, aeval (fun i => aeval y (F i)) p = 0 := by
  rw [generic_image_zero_iff F hx p, MvPolynomial.funext_iff]
  apply forall_congr'
  intro y
  rw [← MvPolynomial.comp_aeval_apply F (aeval y) p, map_zero]
  rfl

end Q484.Rank
