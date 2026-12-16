import Q484.Curve.StollTranslatedFirst
import Q484.Curve.StollArcFirst
import Q484.Curve.StollTranslate
import Q484.Curve.StollMapTangent
import Q484.Curve.StollFirstOrder
import Q484.Curve.StollSmoothDVR
import Q484.Curve.StollLocalExpansion
import Q484.Curve.CpBasisLog
import Q484.Curve.StollBasisAffine
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module Filter Topology
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

theorem stoll_immersed_arc {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {n : ℕ} (C : Over (Spec (.of k)))
    [IsIntegral C.left] [LocallyOfFiniteType C.hom]
    (A : AbelianVariety k) (f : C ⟶ A.variety) [Mono f.left]
    (basis : Basis (Fin n) k (lieSpace A.variety A.origin))
    (Γ : AddSubgroup A.points) (q : ℕ) [Fact q.Prime] [Algebra k (PadicComplex q)]
    (bot : stollFixed A Γ (A.basisLog basis q (PadicComplex q)) = ⊥)
    (x : fieldSource k ⟶ C) [IsDiscreteValuationRing (stollStalk C x)]
    (π : stollStalk C x) (irr : Irreducible π)
    (B : C.left.Opens) (hB : IsAffineOpen B) (hx : pointSupport C x ∈ B)
    (y : PadicComplex q → (Over.mk (fieldSpecMap k (PadicComplex q)) ⟶ C))
    (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex q)) ∈ B)
    (h0 : y 0 = fieldPointArrow k (PadicComplex q) ≫ x)
    (analytic : ∀ a, AnalyticAt (PadicComplex q) (fun w => sectionValue B a (y w).left (hy w)) 0)
    (b : Γ(C.left,B)) (hb : (fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w)
    (hbπ : C.left.presheaf.germ B (pointSupport C x) hx b = π) :
    let H := cpBasisLog A basis q
    let N := A.basisLog basis q (PadicComplex q)
        let v : PadicComplex q → A.trivialExtension.ambientPoints (PadicComplex q) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w - v 0)
        AnalyticAt (PadicComplex q) g 0 ∧
        ExactSeriesOrder (annihilatorIdeal (Submodule.span (PadicComplex q) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g)) 1 := by
  intro H N
  obtain ⟨expand,param⟩ := stollLocalExpansion C x π irr
  intro v g
  obtain ⟨chart,good,hchart,_⟩ := stollBasisAffine A basis
  have hH := (cpBasisLog_spec A basis q).2.2 chart good hchart
  obtain ⟨hg,hzero,hfirst⟩ := stollTranslatedFirst C B hB y hy analytic A f chart good H hH
  let u := stollParameterTangent C x expand (stollExpansionResidue C x expand)
  have hu := stollParameterTangent_ne C x expand (stollExpansionResidue C x expand) π param
  obtain ⟨F,hF,eq,trans⟩ := stollTranslate C x A f
  obtain ⟨w,hw,coord⟩ := stollMapTangent C A F x hF u chart good
  refine ⟨hg,stollFirstOrderAt C A f chart good Γ N bot x u hu (localIntegralTaylor g) hzero w ?_
    (hw.trans (trans u))⟩
  funext i
  refine (hfirst i).trans ?_
  rw [Function.comp_apply,coord]
  have ev := stollTranslateCoord C x B hB y hy h0 analytic A f chart F hF (fun z => eq _ (y z)) i
  exact stollArcFirst C x B hB hx y hy h0 analytic b hb π irr expand param hbπ
    _ (stollMapTangentMem C A F x hF chart) _ _ ev

end Q484.Curve
