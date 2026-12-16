import Mathlib

namespace Q484.Crystal

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem ratParameter_hom (x : L) (hx : Transcendental k x) :
    ∃ f : RatFunc k →ₐ[k] L, f RatFunc.X = x := by
  refine ⟨(IntermediateField.adjoin k {x}).val.comp
    (RatFunc.algEquivOfTranscendental x hx).toAlgHom, ?_⟩
  exact RatFunc.algEquivOfTranscendental_X x hx

theorem ratParameter_algebra (x : L) (hx : Transcendental k x) :
    ∃ a : Algebra (RatFunc k) L, letI := a;
      (algebraMap (RatFunc k) L) RatFunc.X = x ∧ IsScalarTower k (RatFunc k) L := by
  obtain ⟨f, hf⟩ := ratParameter_hom x hx
  letI : Algebra (RatFunc k) L := f.toRingHom.toAlgebra
  refine ⟨f.toRingHom.toAlgebra, hf, ?_⟩
  exact IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)

end Q484.Crystal

