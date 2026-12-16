
import Q484.Curve.StollProductFormula
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]

theorem stollFramePrincipal (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (K : Pts →₀ ℤ)
    (G : Type*) [AddCommGroup G] [Module k G] (E : G ≃ₗ[k] stollSections C π irr K)
    (germ : ∀ x : Pts, G →ₗ[k] stollStalk C x)
    (a : Pts → Fˣ) (relation : ∀ x w,
      algebraMap (stollStalk C x) F (germ x w) = (a x).val * (E w).val)
    (ord : ∀ x, stollPrincipal C hxC π irr (a x) x = K x) :
    (∀ x, Function.Injective (germ x)) ∧
      ∀ w : G, w ≠ 0 → {x | π x ∣ germ x w}.Finite := by
  classical
  have inj (x : Pts) : Function.Injective (germ x) := by
    intro u v h
    apply E.injective
    apply Subtype.ext
    apply mul_left_cancel₀ (a x).ne_zero
    rw [← relation,← relation,h]
  refine ⟨inj,?_⟩
  intro w hw
  have h : (E w).val ≠ 0 := by
    intro he
    exact hw (E.injective ((Subtype.ext he : E w = 0).trans (map_zero E).symm))
  let r : Fˣ := Units.mk0 _ h
  apply (K.support.finite_toSet.union (stollPrincipal C hxC π irr r).support.finite_toSet).subset
  intro x hx
  by_contra hn
  have hk : K x = 0 := by
    by_contra he
    exact hn (Or.inl (Finsupp.mem_support_iff.mpr he))
  have hr : stollPrincipal C hxC π irr r x = 0 := by
    by_contra he
    exact hn (Or.inr (Finsupp.mem_support_iff.mpr he))
  have nz := (map_ne_zero_iff _ (inj x)).mpr hw
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible nz (irr x)
  have eq := stollOrd_normalized (irr x) u n (a x * r) (by rw [← hu]; exact (relation x w).symm)
  rw [stollOrd_mul] at eq
  change stollPrincipal C hxC π irr (a x) x + stollPrincipal C hxC π irr r x = (n : ℤ) at eq
  rw [ord,hk,hr] at eq
  have : n = 0 := by omega
  rw [this,pow_zero,mul_one] at hu
  change π x ∣ germ x w at hx
  rw [hu] at hx
  exact (irr x).not_isUnit (isUnit_of_dvd_one (u.val_inv ▸ dvd_mul_of_dvd_left hx (↑u⁻¹)))

end Q484.Curve
