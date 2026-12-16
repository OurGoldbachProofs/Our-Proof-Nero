import Mathlib

namespace Q484.Curve
open Module

theorem sigmaCoefficientDimension {D E : Type*} [DivisionRing D] [Algebra ℚ D]
    [Ring E] [Nontrivial E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (inc : D →ₐ[ℚ] E) (S : Subalgebra ℚ E) (h : inc.range ≤ S) :
    ∃ dimD : ℕ, 0 < dimD ∧ finrank ℚ S.toSubmodule = dimD * finrank ℚ D ∧
      (dimD = 1 ↔ S = inc.range) := by
  letI : FiniteDimensional ℚ D := Module.Finite.of_injective inc.toLinearMap inc.injective
  let ι := inc.codRestrict S fun d => h (show inc d ∈ inc.range from ⟨d,rfl⟩)
  letI : Module D S := Module.compHom _ ι.toRingHom
  haveI : IsScalarTower ℚ D S := by
    constructor
    intro r x y
    change ι (r • x) * y = r • (ι x * y)
    rw [map_smul, smul_mul_assoc]
  have dim : finrank ℚ S.toSubmodule = finrank D S * finrank ℚ D := by
    rw [mul_comm]
    exact (Module.finrank_mul_finrank ℚ D S).symm
  have img : finrank ℚ inc.range.toSubmodule = finrank ℚ D := by
    exact LinearMap.finrank_range_of_inj (f := inc.toLinearMap) inc.injective
  have pos : 0 < finrank ℚ D := Module.finrank_pos
  have ge : finrank ℚ inc.range.toSubmodule ≤ finrank ℚ S.toSubmodule :=
    Submodule.finrank_mono (show inc.range.toSubmodule ≤ S.toSubmodule from h)
  rw [img,dim] at ge
  refine ⟨finrank D S,?_,dim,?_⟩
  · by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at ge
    exact (not_le_of_gt pos) ge
  constructor
  · intro hone
    rw [hone,one_mul] at dim
    have eq : inc.range.toSubmodule = S.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq h (img.trans dim.symm)
    ext x
    exact SetLike.ext_iff.mp eq.symm x
  · intro he
    have eq : finrank ℚ S.toSubmodule = finrank ℚ D := by rw [he,img]
    exact Nat.eq_of_mul_eq_mul_right pos (dim.symm.trans (eq.trans (one_mul _).symm))

end Q484.Curve
