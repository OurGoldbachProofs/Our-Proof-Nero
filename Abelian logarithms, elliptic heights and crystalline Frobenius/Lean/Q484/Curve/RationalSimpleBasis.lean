import Q484.Curve.RationalSimpleArc
import Q484.Rank.ComplexPadic
import Q484.Curve.AffineGood
import Q484.Geometry.BasisLog
import Q484.Curve.ModelBaseObject
import Q484.Curve.ModelProductBase
import Q484.Curve.ModelEtaleBase
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] schemePointZariski pointZariski
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
variable {F K L : Type}  [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] 
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 5000000 in
theorem rational_simple_basis [CharZero F] [Algebra ℚ L] [IsAlgClosed F] 
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (dim : topologicalKrullDim X.left ≤ 1)
    (x : Over.mk (fieldSpecMap F L) ⟶ X)
    (hx : ¬ ∃ r : fieldSource F ⟶ X, fieldPointArrow F L ≫ r = x)
    [Algebra.IsAlgebraic ℚ F] [Countable F] (B₀ : AbelianVariety ℚ) {g : ℕ}
    (b : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    [IsAlgClosed L]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (positive : 0 < Module.finrank F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (simple : modelSimple (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F))
    (fg : Module.Finite ℤ ↥(fieldEndRing (modelBaseObject B₀ F) F))
    [Module.Finite ℤ B₀.points]
    (trans : (Fin g → L) ≃ₗ[L] E)
    (morph : X ⟶ (modelBaseObject B₀ F).variety)
    (c : E) (hzero : c ∈ Submodule.span L (Set.range fun x => trans ((modelBaseObject B₀ F).basisLog b p L (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x))))
    (gap : finrank ℤ B₀.points + 2 ≤ g)
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : (modelBaseObject B₀ F).points) - Additive.ofMul (z.2 ≫ morph)) : Set (modelBaseObject B₀ F).points)) :
    ∃ C₀ : (modelBaseObject B₀ F).parameters (Fin g),
      (modelBaseObject B₀ F).goodParameters C₀ ∧ IsAffineOpen C₀.U ∧
      (∀ v i, Lie.eval (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin v (C₀.germ i) =
        b.repr v i) ∧
    let A₀ := modelBaseObject B₀ F
    let iso₀ := modelBaseIso B₀ F
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (t : Γ(X.left,U))
      (v : L → (Over.mk (fieldSpecMap F L) ⟶ X))
      (hv : ∀ z, (v z).left (⊥ : PrimeSpectrum L) ∈ U),
      v 0 = x ∧ Transcendental F (sectionValue U t (v 0).left (hv 0)) ∧
      (∀ a, AnalyticAt L (fun z => sectionValue U a (v z).left (hv z)) 0) ∧
      ((fun z => sectionValue U t (v z).left (hv z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t (v 0).left (hv 0) + z) ∧
      ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive A₀.trivialExtension C₀
        (fun z => Additive.ofMul (v z ≫ morph)) trans.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ w, restrictPoints A₀.trivialExtension.total (fieldPointArrow F L) w =
        Additive.ofMul (v z ≫ morph) - Additive.ofMul (v 0 ≫ morph) →
        f z = c + trans ((modelBaseObject B₀ F).basisLog b p L w))) ∧
    ExactIntegralOrder (Submodule.span L (Set.range fun x => trans ((modelBaseObject B₀ F).basisLog b p L (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 := by
  classical
  let A := modelBaseObject B₀ F
  obtain ⟨C,hc,ec⟩ := A.trivialExtension.basisChart b
  obtain ⟨C₀,h₀,ha,_,he⟩ := affine_good_restrict A C hc
  have hn : ∀ v i, Lie.eval A.variety A.origin v (C₀.germ i) = b.repr v i := by
    intro v i
    rw [he i]
    exact ec v i
  exact ⟨C₀,h₀,ha,hn,rational_simple_arc X dim x hx B₀ C₀ p h₀ ff polar main hdense positive
    simple fg (A.basisLog b p L) (A.basisLog_normalized b p L C₀ h₀ hn)
    trans morph c hzero gap ha gen⟩

set_option maxHeartbeats 4000000 in
theorem rational_simple_basis_cp {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (p : ℕ) [Fact p.Prime] [Algebra F (PadicComplex p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace (PadicComplex p) E]
    [FiniteDimensional (PadicComplex p) E] 
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (dim : topologicalKrullDim X.left ≤ 1)
    (x : Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ X)
    (hx : ¬ ∃ r : fieldSource F ⟶ X, fieldPointArrow F (PadicComplex p) ≫ r = x)
    [Algebra.IsAlgebraic ℚ F] [Countable F] (B₀ : AbelianVariety ℚ) {g : ℕ}
    (b : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm)
    (positive : 0 < Module.finrank F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (simple : modelSimple (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F))
    (fg : Module.Finite ℤ ↥(fieldEndRing (modelBaseObject B₀ F) F))
    [Module.Finite ℤ B₀.points]
    (trans : (Fin g → (PadicComplex p)) ≃ₗ[(PadicComplex p)] E)
    (morph : X ⟶ (modelBaseObject B₀ F).variety)
    (c : E) (hzero : c ∈ Submodule.span (PadicComplex p) (Set.range fun x => trans ((modelBaseObject B₀ F).basisLog b p (PadicComplex p) (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x))))
    (gap : finrank ℤ B₀.points + 2 ≤ g)
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : (modelBaseObject B₀ F).points) - Additive.ofMul (z.2 ≫ morph)) : Set (modelBaseObject B₀ F).points)) :
    ∃ C₀ : (modelBaseObject B₀ F).parameters (Fin g),
      (modelBaseObject B₀ F).goodParameters C₀ ∧ IsAffineOpen C₀.U ∧
      (∀ v i, Lie.eval (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin v (C₀.germ i) =
        b.repr v i) ∧
    let A₀ := modelBaseObject B₀ F
    let iso₀ := modelBaseIso B₀ F
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (t : Γ(X.left,U))
      (v : (PadicComplex p) → (Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ X))
      (hv : ∀ z, (v z).left (⊥ : PrimeSpectrum (PadicComplex p)) ∈ U),
      v 0 = x ∧ Transcendental F (sectionValue U t (v 0).left (hv 0)) ∧
      (∀ a, AnalyticAt (PadicComplex p) (fun z => sectionValue U a (v z).left (hv z)) 0) ∧
      ((fun z => sectionValue U t (v z).left (hv z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t (v 0).left (hv 0) + z) ∧
      ∃ f : (PadicComplex p) → E, AnalyticAt (PadicComplex p) f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive A₀.trivialExtension C₀
        (fun z => Additive.ofMul (v z ≫ morph)) trans.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ w, restrictPoints A₀.trivialExtension.total (fieldPointArrow F (PadicComplex p)) w =
        Additive.ofMul (v z ≫ morph) - Additive.ofMul (v 0 ≫ morph) →
        f z = c + trans ((modelBaseObject B₀ F).basisLog b p (PadicComplex p) w))) ∧
    ExactIntegralOrder (Submodule.span (PadicComplex p) (Set.range fun x => trans ((modelBaseObject B₀ F).basisLog b p (PadicComplex p) (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 := by
  exact rational_simple_basis X dim x hx B₀ b p ff polar main (complexPadic_dense p)
    positive simple fg trans morph c hzero gap gen

end Q484.Curve

