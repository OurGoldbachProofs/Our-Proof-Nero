import Q484.Curve.StollImmersedArc
import Q484.Curve.StollPointArc
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module Filter Topology
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

theorem stoll_immersed_simple {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {n : ℕ} (C : Over (Spec (.of k)))
    [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom] (hd : topologicalKrullDim C.left = 1)
    (A : AbelianVariety k) (f : C ⟶ A.variety) [Mono f.left]
    (basis : Basis (Fin n) k (lieSpace A.variety A.origin))
    (Γ : AddSubgroup A.points) (q : ℕ) [Fact q.Prime] [Algebra k (PadicComplex q)]
    (bot : stollFixed A Γ (A.basisLog basis q (PadicComplex q)) = ⊥)
    (x : fieldSource k ⟶ C) :
    let H := cpBasisLog A basis q
    let N := A.basisLog basis q (PadicComplex q)
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
        (y : PadicComplex q → (Over.mk (fieldSpecMap k (PadicComplex q)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex q)) ∈ B),
        y 0 = fieldPointArrow k (PadicComplex q) ≫ x ∧
        (∀ a, AnalyticAt (PadicComplex q) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        Irreducible (C.left.presheaf.germ B (pointSupport C x) hx b) ∧
        let v : PadicComplex q → A.trivialExtension.ambientPoints (PadicComplex q) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w - v 0)
        AnalyticAt (PadicComplex q) g 0 ∧
        ExactSeriesOrder (annihilatorIdeal (Submodule.span (PadicComplex q) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g)) 1 := by
  intro H N
  letI := stollSmoothDVR C hd x
  obtain ⟨π,irr⟩ := IsDiscreteValuationRing.exists_irreducible (stollStalk C x)
  obtain ⟨B,hB,hx,y,hy,h0,analytic,b,hb,hbπ⟩ := stollPointArc (PadicComplex q) C x π irr
  refine ⟨B,hB,hx,y,hy,h0,analytic,b,hb,by rw [hbπ]; exact irr,?_⟩
  exact stoll_immersed_arc C A f basis Γ q bot x π irr B hB hx y hy h0 analytic b hb hbπ

end Q484.Curve
