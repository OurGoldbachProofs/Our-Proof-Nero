import Q484.Curve.RationalSimpleBasis
import Q484.Curve.CpBasisLog
import Q484.Curve.ArcFieldContinuous
import Q484.Curve.IntegralReparam
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] schemePointZariski pointZariski
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
set_option maxHeartbeats 4000000 in
theorem rational_simple_cp {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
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
    (hzero : trans (cpBasisLog (modelBaseObject B₀ F) b p (Additive.ofMul (x ≫ morph))) ∈
      Submodule.span (PadicComplex p) (Set.range fun y => trans ((modelBaseObject B₀ F).basisLog b p
        (PadicComplex p) (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) y))))
    (gap : finrank ℤ B₀.points + 2 ≤ g)
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : (modelBaseObject B₀ F).points) - Additive.ofMul (z.2 ≫ morph)) : Set (modelBaseObject B₀ F).points)) :
    let A₀ := modelBaseObject B₀ F
    let iso₀ := modelBaseIso B₀ F
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (t : Γ(X.left,U))
      (v : (PadicComplex p) → (Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ X))
      (hv : ∀ z, (v z).left (⊥ : PrimeSpectrum (PadicComplex p)) ∈ U),
      v 0 = x ∧ Transcendental F (sectionValue U t (v 0).left (hv 0)) ∧
      (∀ a, AnalyticAt (PadicComplex p) (fun z => sectionValue U a (v z).left (hv z)) 0) ∧
      ((fun z => sectionValue U t (v z).left (hv z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t (v 0).left (hv 0) + z) ∧
      let f := fun z => trans (cpBasisLog A₀ b p (Additive.ofMul (v z ≫ morph)))
      AnalyticAt (PadicComplex p) f 0 ∧
      ExactIntegralOrder (Submodule.span (PadicComplex p) (Set.range fun y =>
        trans (A₀.basisLog b p (PadicComplex p) (modelInclusion A₀ B₀ iso₀ y))))
        (localIntegralTaylor f) 1 := by
  letI : CompleteSpace E := FiniteDimensional.complete (PadicComplex p) E
  let A := modelBaseObject B₀ F
  let c := trans (cpBasisLog A b p (Additive.ofMul (x ≫ morph)))
  obtain ⟨C,hC,_,hb,U,hU,t,v,hv,hx0,ht,ha,hl,f,hf,_,⟨hp,_⟩,ho⟩ :=
    rational_simple_basis_cp p X dim x hx B₀ b ff polar main positive simple fg trans morph c hzero gap gen
  refine ⟨U,hU,t,v,hv,hx0,ht,ha,hl,?_⟩
  let y : PadicComplex p → A.trivialExtension.ambientPoints (PadicComplex p) :=
    fun z => Additive.ofMul (v z ≫ morph)
  have ec : c = trans (cpBasisLog A b p (y 0)) := by unfold y c; rw [hx0]
  rw [ec] at hp
  have hg := (cpBasisLog_spec A b p).2.2 C hC hb
  have he : f =ᶠ[𝓝 0] fun z => trans (cpBasisLog A b p (y z)) :=
    hg.primitive p (A.trivial_goodParameters C hC) (x := y) (T := trans.toLinearMap)
      (arc_field_sub_tendsto U hU v hv ha A morph) hp
  rw [localIntegralTaylor_congr he] at ho
  exact ⟨hf.congr he,ho⟩

end Q484.Curve



