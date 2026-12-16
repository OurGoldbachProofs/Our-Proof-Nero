import Q484.Curve.RationalSimpleOrder
import Q484.Curve.SchemeGeneratedCurveOrder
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
theorem rational_simple_arc [CharZero F] [Algebra ℚ L] [IsAlgClosed F] 
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (dim : topologicalKrullDim X.left ≤ 1)
    (x : Over.mk (fieldSpecMap F L) ⟶ X)
    (hx : ¬ ∃ r : fieldSource F ⟶ X, fieldPointArrow F L ≫ r = x)
    [Algebra.IsAlgebraic ℚ F] [Countable F] (B₀ : AbelianVariety ℚ) {g : ℕ}
    (C₀ : (modelBaseObject B₀ F).parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : (modelBaseObject B₀ F).goodParameters C₀)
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
    (log₀ : (modelBaseObject B₀ F).points →+ (Fin g → L)) (norm₀ : (modelBaseObject B₀ F).normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (morph : X ⟶ (modelBaseObject B₀ F).variety)
    (c : E) (hzero : c ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x))))
    (gap : finrank ℤ B₀.points + 2 ≤ g)
    (hC : IsAffineOpen C₀.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : (modelBaseObject B₀ F).points) - Additive.ofMul (z.2 ≫ morph)) : Set (modelBaseObject B₀ F).points)) :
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
        f z = c + trans (log₀ w))) ∧
    ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 := by
  classical
  obtain ⟨U,hU,hu,t,w,hw,point,ht,ha,hlin,f,hf,hf0,hprim,hord⟩ :=
    rational_simple_order X dim x hx B₀ C₀ p good₀ ff polar main hdense positive simple fg
      log₀ norm₀ trans morph c hzero gap hC gen
  letI : Nonempty U := ⟨⟨_,hu⟩⟩
  let i : Over.mk (chartBase F Γ(X.left,U)) ⟶ X :=
    Over.homMk hU.fromSpec (sectionAlgebra_fromSpec (A := X) U hU)
  let v := fun z => basicChartPoint (w z) ≫ i
  have hv (z : L) : (v z).left (⊥ : PrimeSpectrum L) ∈ U := by
    change hU.fromSpec _ ∈ (U : Set X.left)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self _
  have he (z : L) : ambientEval U (v z) (hv z) = w z := by
    have h : CommRingCat.ofHom (ambientEval U (v z) (hv z)).toRingHom =
        CommRingCat.ofHom (w z).toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono hU.fromSpec).mp
      exact ambientEval_fromSpec U (v z) (hv z) hU
    exact AlgHom.ext fun a => ConcreteCategory.congr_hom h a
  have hev (z : L) (a : Γ(X.left,U)) :
      sectionValue U a (v z).left (hv z) = w z a := DFunLike.congr_fun (he z) a
  refine ⟨U,hU,t,v,hv,?_,?_,?_,?_,f,hf,hf0,?_,hord⟩
  · exact point
  · rw [hev]
    exact ht
  · intro a
    simp only [hev]
    exact ha a
  · simp only [hev]
    exact hlin
  · simp only [v,Category.assoc]
    exact hprim

end Q484.Curve


