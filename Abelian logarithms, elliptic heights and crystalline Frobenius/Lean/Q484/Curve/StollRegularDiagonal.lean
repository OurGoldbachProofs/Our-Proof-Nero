import Q484.Curve.StollDiagonalSections
import Q484.Curve.StollProductFormula

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]

theorem stollRegularDiagonal (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (R : Pts →₀ ℤ) (a : Pts → Fˣ) (ord : ∀ x, stollPrincipal C hxC π irr (a x) x = R x)
    (z : F) (h : ∀ x : Pts, ∃ u : stollStalk C x,
      algebraMap (stollStalk C x) F u = (a x).val * z) :
    z ∈ stollSections C π irr R := by
  by_cases hz : z = 0
  · rw [hz]
    exact Submodule.zero_mem _
  let r := Units.mk0 z hz
  apply (stollSections_mem C hxC π irr R r).mpr
  intro x
  obtain ⟨u,hu⟩ := h x
  rw [← ord x,← Finsupp.add_apply,← stollPrincipal_mul]
  exact stollOrd_nonneg (irr x) (a x*r) u hu

theorem stollRegularDiagonal_germ
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (R : Pts →₀ ℤ) (a : Pts → Fˣ)
    (germ : ∀ x : Pts, stollSections C π irr R →ₗ[k] stollStalk C x)
    (rel : ∀ x w, algebraMap (stollStalk C x) F (germ x w) = (a x).val * w.val)
    {n : ℕ} (z : Fin n → F) (hz : ∀ i, z i ∈ stollSections C π irr R)
    (x : Pts) (i : Fin n) (u : stollStalk C x)
    (hu : algebraMap (stollStalk C x) F u = (a x).val * z i) :
    germ x (stollDiagonalPull (stollSections C π irr R) z hz (LinearMap.proj i)) = u := by
  apply IsFractionRing.injective (stollStalk C x) F
  rw [rel,hu]
  congr 1
  change ∑ j, (Pi.single j (1 : k) : Fin n → k) i • z j = z i
  simp [Pi.single_apply,ite_smul]

end Q484.Curve
