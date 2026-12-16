import Q484.Curve.StollProductFormula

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

theorem stollSections_mul_sub (K D : Pts →₀ ℤ) {u f : F}
    (hu : u ∈ stollSections C π irr (K - D)) (hf : f ∈ stollSections C π irr D) :
    u * f ∈ stollSections C π irr K := by
  intro x
  rw [map_mul]
  exact (mul_le_mul (hu x) (hf x) zero_le zero_le).trans
    (by rw [← WithZero.exp_add, Finsupp.sub_apply, sub_add_cancel])

theorem stollSections_sub_le (K D : Pts →₀ ℤ) (hD : ∀ x, 0 ≤ D x) :
    stollSections C π irr (K - D) ≤ stollSections C π irr K := by
  intro u hu x
  exact (hu x).trans (WithZero.exp_le_exp.mpr (by
    rw [Finsupp.sub_apply]
    exact sub_le_self _ (hD x)))

theorem stollSections_sub_mem (K D : Pts →₀ ℤ) (r : Fˣ) :
    r.val ∈ stollSections C π irr (K - D) ↔
      ∀ x, D x ≤ K x + stollPrincipal C hxC π irr r x := by
  rw [stollSections_mem C hxC π irr]
  apply forall_congr'
  intro x
  rw [Finsupp.sub_apply]
  omega

theorem stollSections_sub_mem_iff (K D : Pts →₀ ℤ) (u : F) :
    u ∈ stollSections C π irr (K - D) ↔
      ∀ h : u ≠ 0, ∀ x, D x ≤ K x + stollPrincipal C hxC π irr (Units.mk0 u h) x := by
  constructor
  · intro hu h
    exact (stollSections_sub_mem C hxC π irr K D (Units.mk0 u h)).mp hu
  · intro h
    by_cases hu : u = 0
    · subst u
      exact Submodule.zero_mem _
    exact (stollSections_sub_mem C hxC π irr K D (Units.mk0 u hu)).mpr (h hu)

end
end Q484.Curve
