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

include hxC in
theorem stollRRSections
    (rr : ∃ g : ℤ, ∀ D, stollDegree D + 1 - g ≤ (finrank k (stollSections C π irr D) : ℤ)) :
    (∃ D, stollSections C π irr D = ⊥) ∧
    (∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C π irr D ≠ ⊥) := by
  classical
  constructor
  · have hj := LocallyOfFiniteType.jacobsonSpace C.hom
    obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty : (Set.univ : Set C.left).Nonempty) isOpen_univ.isLocallyClosed
    obtain ⟨x,_⟩ := exists_point_of_closed C z hz
    let D : Pts →₀ ℤ := Finsupp.single x (-1)
    refine ⟨D,eq_bot_iff.mpr ?_⟩
    intro a ha
    rw [Submodule.mem_bot]
    by_contra hn
    let u := Units.mk0 a hn
    have h := (stollSections_mem C hxC π irr D u).mp ha
    have he : 0 ≤ stollDegree (D + stollPrincipal C hxC π irr u) :=
      Finset.sum_nonneg (fun y _ => h y)
    rw [map_add,stollPrincipal_productFormula C hxC π irr rr,add_zero] at he
    have hd : stollDegree D = -1 := by
      change (Finsupp.single x (-1 : ℤ)).sum (fun _ n => n) = -1
      rw [Finsupp.sum_single_index (by rfl)]
    omega
  · obtain ⟨g,hg⟩ := rr
    refine ⟨g,fun D hD he => ?_⟩
    have h := hg D
    rw [he,finrank_bot] at h
    omega

end
end Q484.Curve
