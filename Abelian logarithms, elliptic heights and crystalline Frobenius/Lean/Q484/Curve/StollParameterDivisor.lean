import Q484.Curve.StollPrincipal

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
set_option maxHeartbeats 950000

variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
    [Algebra k C.left.functionField]
    [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

theorem stollParameterDivisor (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (δ : Derivation k F F) (t : F) (ht : δ t = 1)
    (finite : {x : Pts | ¬ ∃ c : k, algebraMap (stollStalk C x) F (π x) =
      t - algebraMap k F c}.Finite)
    (ne : ∀ x, δ (algebraMap (stollStalk C x) F (π x)) ≠ 0) :
    ∃ (a : Pts → Fˣ) (R : Pts →₀ ℤ),
      (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) F (π x)))⁻¹) ∧
      (Set.range a).Finite ∧ ∀ x, stollPrincipal C hxC π irr (a x) x = R x := by
  classical
  let a : Pts → Fˣ := fun x => Units.mk0 _ (inv_ne_zero (ne x))
  have ha (x : Pts) (h : ∃ c : k, algebraMap (stollStalk C x) F (π x) =
      t - algebraMap k F c) : a x = 1 := by
    obtain ⟨c,hc⟩ := h
    apply Units.ext
    change (δ (algebraMap (stollStalk C x) F (π x)))⁻¹ = 1
    rw [hc,map_sub,δ.map_algebraMap,ht,sub_zero,inv_one]
  have hs : (Function.support fun x => stollPrincipal C hxC π irr (a x) x).Finite := by
    apply finite.subset
    intro x hx h
    apply hx
    change stollPrincipal C hxC π irr (a x) x = 0
    rw [ha x h]
    have e := stollPrincipal_mul C hxC π irr (1 : Fˣ) 1
    rw [one_mul] at e
    have hz := DFunLike.congr_fun e x
    rw [Finsupp.add_apply] at hz
    omega
  refine ⟨a,Finsupp.ofSupportFinite _ hs,fun _ => rfl,?_,fun _ => rfl⟩
  apply ((finite.image a).insert (1 : Fˣ)).subset
  rintro _ ⟨x,rfl⟩
  by_cases h : ∃ c : k, algebraMap (stollStalk C x) F (π x) = t - algebraMap k F c
  · exact Or.inl (ha x h)
  · exact Or.inr ⟨x,h,rfl⟩

end Q484.Curve

