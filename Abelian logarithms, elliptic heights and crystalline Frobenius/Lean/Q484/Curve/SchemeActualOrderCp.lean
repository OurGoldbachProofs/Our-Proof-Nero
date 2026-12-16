import Q484.Curve.IntegralGerm
import Q484.Curve.SchemeBasisOrderCp
import Q484.Curve.CpBasisLog
import Q484.Curve.ArcFieldContinuous
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] schemePointZariski pointZariski
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
set_option maxHeartbeats 4000000 in
theorem scheme_actual_order_cp {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (p : ℕ) [Fact p.Prime] [Algebra F (PadicComplex p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace (PadicComplex p) E]
    [FiniteDimensional (PadicComplex p) E] 
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (dim : topologicalKrullDim X.left ≤ 1)
    (x : Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ X)
    (hx : ¬ ∃ r : fieldSource F ⟶ X, fieldPointArrow F (PadicComplex p) ≫ r = x)
    {I : Type} [Fintype I] (e : I → ℕ)
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (B₀ : AbelianVariety k) (Bfac : I → AbelianVariety k) {g : ℕ}
    (b : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))

    [Algebra.IsAlgebraic ℚ F]
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm)
    (positive : ∀ i, 0 < Module.finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    (fg : ∀ i, Module.Finite ℤ ↥(fieldEndRing (modelBaseObject (Bfac i) F) F))
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (trans : (Fin g → (PadicComplex p)) ≃ₗ[(PadicComplex p)] E)
    (P : AbelianVariety k) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B₀.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (morph : X ⟶ (modelBaseObject B₀ F).variety)
    (hzero : trans (cpBasisLog (modelBaseObject B₀ F) b p (Additive.ofMul (x ≫ morph))) ∈ Submodule.span (PadicComplex p) (Set.range fun x => trans ((modelBaseObject B₀ F).basisLog b p (PadicComplex p) (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x))))
    (proper : Submodule.span (PadicComplex p) (Set.range fun x => trans ((modelBaseObject B₀ F).basisLog b p (PadicComplex p) (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x))) ≠ ⊤)

    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : (modelBaseObject B₀ F).points) - Additive.ofMul (z.2 ≫ morph)) : Set (modelBaseObject B₀ F).points)) :
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (t : Γ(X.left,U))
      (v : (PadicComplex p) → (Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ X))
      (hv : ∀ z, (v z).left (⊥ : PrimeSpectrum (PadicComplex p)) ∈ U),
      v 0 = x ∧ Transcendental F (sectionValue U t (v 0).left (hv 0)) ∧
      (∀ a, AnalyticAt (PadicComplex p) (fun z => sectionValue U a (v z).left (hv z)) 0) ∧
      ((fun z => sectionValue U t (v z).left (hv z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t (v 0).left (hv 0) + z) ∧
      let f := fun z => trans (cpBasisLog (modelBaseObject B₀ F) b p (Additive.ofMul (v z ≫ morph)))
      AnalyticAt (PadicComplex p) f 0 ∧
      (ExactIntegralOrder (Submodule.span (PadicComplex p) (Set.range fun x => trans ((modelBaseObject B₀ F).basisLog b p (PadicComplex p) (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x)))) (localIntegralTaylor f) 1 ∨
        ExactIntegralOrder (Submodule.span (PadicComplex p) (Set.range fun x => trans ((modelBaseObject B₀ F).basisLog b p (PadicComplex p) (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x)))) (localIntegralTaylor f) 2) := by
  letI : CompleteSpace E := FiniteDimensional.complete (PadicComplex p) E
  let A := modelBaseObject B₀ F
  let H := cpBasisLog A b p
  obtain ⟨C,hC,_,ec,U,hU,t,v,hv,h0,ht,ha,he,f,hf,_,prim,ord⟩ :=
    scheme_basis_order_cp p X dim x hx e B₀ Bfac b orth ff polar main positive simple fg
      trans P ρ h φ morph (trans (H (Additive.ofMul (x ≫ morph)))) hzero proper gen
  refine ⟨U,hU,t,v,hv,h0,ht,ha,he,?_⟩
  have hc := arc_field_sub_tendsto U hU v hv ha A morph
  have germ := (cpBasisLog_spec A b p).2.2 C hC ec
  have hprim : ambientLogPrimitive A.trivialExtension C
      (fun z => Additive.ofMul (v z ≫ morph)) trans.toLinearMap
      (trans (H (Additive.ofMul (v 0 ≫ morph)))) f := by
    rw [h0]
    exact prim
  have eq := germ.primitive p (A.trivial_goodParameters C hC) hc hprim
  obtain ⟨hg,heq⟩ := integral_germ hf eq
  refine ⟨hg,?_⟩
  rw [heq] at ord
  exact ord

end Q484.Curve


