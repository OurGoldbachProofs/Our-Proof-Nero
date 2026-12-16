import Q484.Curve.StollArcDerivativeTaylor
import Q484.Curve.StollArcAnalytic
import Q484.Curve.StollTaylorPrimitive
namespace Q484.Curve
open Filter Topology CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Countable k]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [LocallyOfFiniteType C.hom]
local notation "FF" => C.left.functionField

theorem stollArcLogTaylor [Algebra k FF]
    [∀ x : fieldSource k ⟶ C, IsScalarTower k (stollStalk C x) FF]
    (dim : topologicalKrullDim C.left ≤ 1)
    (x : fieldSource k ⟶ C) [IsDiscreteValuationRing (stollStalk C x)]
    (π : stollStalk C x) (irr : Irreducible π)
    (A : AbelianVariety k) {n : ℕ} (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (f : C ⟶ A.variety) (U : C.left.Opens) [Nonempty U] (t : Γ(C.left,U))
    (δ : Derivation k FF FF) (ht : δ (C.left.germToFunctionField U t) = 1)
    (z : Fin n → FF)
    (hP : letI : Algebra Γ(C.left,U) FF := (C.left.germToFunctionField U).hom.toAlgebra
      IsMapDifferential C U t A chart f (diagonalForms (F := k) (C.left.germToFunctionField U t) z))
    (S : Submodule k FF) (hz : ∀ i, z i ∈ S)
    (germ : S →ₗ[k] stollStalk C x)
    (rel : ∀ w, algebraMap (stollStalk C x) FF (germ w) =
      (δ (algebraMap (stollStalk C x) FF π))⁻¹ * w.val)
    (expand : stollStalk C x →ₐ[k] PowerSeries k) (param : expand π = PowerSeries.X)
    (B : C.left.Opens) (hB : IsAffineOpen B) (hx : pointSupport C x ∈ B)
    (y : K → (Over.mk (fieldSpecMap k K) ⟶ C))
    (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum K) ∈ B)
    (h0 : y 0 = fieldPointArrow k K ≫ x)
    (analytic : ∀ a, AnalyticAt K (fun w => sectionValue B a (y w).left (hy w)) 0)
    (b : Γ(C.left,B)) (hb : (fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w)
    (hbπ : C.left.presheaf.germ B (pointSupport C x) hx b = π)
    (ℓ : A.trivialExtension.ambientPoints K →+ (Fin n → K))
    (hℓ : AmbientLogGerm A.trivialExtension chart ℓ) :
    let v : K → A.trivialExtension.ambientPoints K := fun w => Additive.ofMul (y w ≫ f)
    let g := fun w => ℓ (v w - v 0)
    AnalyticAt K g 0 ∧ localIntegralTaylor g = fun i j => algebraMap k K
      (stollSectionPrimitive (stollDiagonalPull S z hz) (expand.toLinearMap.comp germ) i j) := by
  intro v g
  obtain ⟨hg,hd⟩ := stollArcAnalytic C B hB y hy analytic A f chart good ℓ hℓ
  refine ⟨hg,stollTaylorPrimitive (stollDiagonalPull S z hz) (expand.toLinearMap.comp germ)
    g hg (by simp [g]) ?_⟩
  let u := fun i => germ (stollDiagonalPull S z hz (LinearMap.proj i))
  have hu (j : Fin n) : algebraMap (stollStalk C x) FF (u j) =
      (δ (algebraMap (stollStalk C x) FF π))⁻¹ * z j := by
    unfold u
    rw [rel,stollDiagonalSectionProj]
  exact stollArcDerivativeTaylor C dim x π irr A chart good f U t δ ht z hP u hu expand param
    B hB hx y hy h0 analytic b hb hbπ g hg hd

end Q484.Curve
