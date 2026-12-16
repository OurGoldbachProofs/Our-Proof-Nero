import Q484.Curve.StollChart

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] Lie.localAlgebra

variable {k : Type} [Field k] (C : Over (Spec (.of k))) [IsIntegral C.left]
    (x : fieldSource k ⟶ C)
    [IsDiscreteValuationRing (stollStalk C x)]
    (π : stollStalk C x) (irr : Irreducible π)

include irr in
theorem stollResidueParameter_dvd (r : stollStalk C x) :
    π ∣ r - algebraMap k (stollStalk C x) (stollResidue C x r) := by
  have hz : stollResidue C x (r - algebraMap k (stollStalk C x) (stollResidue C x r)) = 0 := by
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  by_cases he : r - algebraMap k (stollStalk C x) (stollResidue C x r) = 0
  · rw [he]
    exact dvd_zero _
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible he irr
  rw [hu] at hz ⊢
  cases n with
  | zero =>
    rw [pow_zero, mul_one] at hz
    exact ((u.isUnit.map (stollResidue C x)).ne_zero hz).elim
  | succ n =>
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

include irr in
theorem stollResidueParameter (r : stollStalk C x) :
    ∃ c : k, π ∣ r - algebraMap k (stollStalk C x) c :=
  ⟨stollResidue C x r, stollResidueParameter_dvd C x π irr r⟩

end Q484.Curve
