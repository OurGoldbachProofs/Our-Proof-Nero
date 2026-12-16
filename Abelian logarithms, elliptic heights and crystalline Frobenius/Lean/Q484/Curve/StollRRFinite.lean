import Q484.Curve.StollSectionMultiply

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry IsDedekindDomain TopologicalSpace Module
open scoped WithZero
noncomputable section
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))

theorem stollRRFinite
    (rr : ∃ g : ℤ, ∀ d : Pts →₀ ℤ, stollDegree d + 1 - g ≤
      (finrank k (stollSections C π irr d) : ℤ))
    (x : Pts) (d : Pts →₀ ℤ) :
    FiniteDimensional k (stollSections C π irr d) := by
  classical
  obtain ⟨g,hg⟩ := rr
  let D : Pts →₀ ℤ := Finsupp.single x (max 0 (g - stollDegree d))
  have deg : stollDegree D = max 0 (g - stollDegree d) := by
    change D.sum (fun _ n => n) = _
    simp [D]
  have eff (y : Pts) : 0 ≤ D y := by
    unfold D
    rw [Finsupp.single_apply]
    split <;> omega
  have big : FiniteDimensional k (stollSections C π irr (d + D)) := by
    apply Module.finite_of_finrank_pos
    have h := hg (d + D)
    rw [map_add,deg] at h
    omega
  have h := stollSections_sub_le C π irr (d + D) D eff
  rw [add_sub_cancel_right] at h
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

end
end Q484.Curve
