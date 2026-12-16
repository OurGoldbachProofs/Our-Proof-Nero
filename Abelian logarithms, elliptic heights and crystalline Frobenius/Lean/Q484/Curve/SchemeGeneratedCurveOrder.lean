import Q484.Curve.TranscendentalGeneratedCurveOrder
import Q484.Curve.ArcSectionPoint
import Q484.Curve.StollIrreducible
import Q484.Curve.GeneratedOpen
import Q484.Curve.CurveOpenDimension
import Q484.Curve.AffineGeneratedCurveOrder
import Q484.Curve.SchemeParameter
import Q484.Curve.ArcTranscendental
import Q484.Curve.GeneratedCurveOrder
import Q484.Curve.BasicCurveGerm
import Q484.Curve.DiagonalUniformOpen
import Q484.Curve.CurvePower
import Q484.Curve.DominantSumOrder
import Q484.Curve.CurveSumDense
import Q484.Curve.PowerProjectionDominant
import Q484.Curve.SumOpen
import Q484.Curve.CurveMapOrder
import Q484.Curve.CurveDominantSum
import Q484.Curve.DiagonalDualTangent
import Q484.Curve.CurveAnalyticMap
import Q484.Curve.CurveSeparating
import Q484.Curve.CurvePairData
import Q484.Curve.DiagonalIndependent
import Q484.Curve.DiagonalAbelianOrder
import Q484.Curve.DiagonalFactor
import Q484.Curve.SplitAbelianOrder
import Q484.Curve.DiagonalForms
import Q484.Curve.IsogenyAbelianOrder
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] schemePointZariski pointZariski
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
variable {F K L : Type}  [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] 
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 4000000 in
theorem scheme_generated_curve_order [CharZero F] [Algebra ℚ L] [IsAlgClosed F] 
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (dim : topologicalKrullDim X.left ≤ 1)
    (x : Over.mk (fieldSpecMap F L) ⟶ X)
    (hx : ¬ ∃ r : fieldSource F ⟶ X, fieldPointArrow F L ≫ r = x)
    {I : Type} [Fintype I] (m n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)]
    {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
    [∀ i, IsScalarTower ℚ (D i) (M i)]
    (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
    (split : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L] [∀ j, CharZero (D j)]
    (A : I → AbelianVariety F)
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (Bfac : I → AbelianVariety k) (iso : ∀ j, (A j).variety ≅ ambientBase (Bfac j).variety F)
    [∀ j, IsMonHom (iso j).hom]
    [∀ j, IsMonHom (iso j).inv]
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (Cfac : ∀ j, (A j).parameters (Fin (d j))) (hgfac : ∀ j, (A j).goodParameters (Cfac j))

    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom]
    (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] M j)

    (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j)
    (transport : ∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v)
    (πk : ∀ i, Fin (e i) → (B₀.variety ⟶ (Bfac i).variety)) [∀ i b, IsMonHom (πk i b)]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (A j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (sq : ∀ i b, π i b ≫ (iso i).hom =
      iso₀.hom ≫ (Over.pullback (fieldSpecMap k F)).map (πk i b))
    (morph : X ⟶ A₀.variety)
    (c : E) (hzero : c ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))))
    (proper : Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ≠ ⊤)
    (hC : IsAffineOpen C₀.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : A₀.points) - Additive.ofMul (z.2 ≫ morph)) : Set A₀.points)) :
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (t : Γ(X.left,U))
      (v : L → (Over.mk (fieldSpecMap F L) ⟶ X))
      (hv : ∀ z, (v z).left (⊥ : PrimeSpectrum L) ∈ U),
      v 0 = x ∧ Transcendental F (sectionValue U t (v 0).left (hv 0)) ∧
      (∀ a, AnalyticAt L (fun z => sectionValue U a (v z).left (hv z)) 0) ∧
      ((fun z => sectionValue U t (v z).left (hv z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t (v 0).left (hv 0) + z) ∧
      ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      ambientLogPrimitive A₀.trivialExtension C₀
        (fun z => Additive.ofMul (v z ≫ morph)) trans.toLinearMap c f ∧
      (ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 ∨
        ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 2) := by
  letI := stoll_variety_irreducible A₀
  letI : AlgebraicGeometry.IsReduced A₀.variety.left := reduced_smooth_scheme A₀.variety.hom
  letI : AlgebraicGeometry.IsIntegral A₀.variety.left :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x.left (⊥ : PrimeSpectrum L) ∈ (⊤ : X.left.Opens) from trivial)
  letI : Nonempty U := ⟨⟨_,hu⟩⟩
  letI : IsDomain Γ(X.left,U) := Function.Injective.isDomain
    (X.left.germToFunctionField U).hom (X.left.germToFunctionField_injective U)
  letI : Algebra.FiniteType F Γ(X.left,U) := curve_section_finite U hU
  let Y := Over.mk (chartBase F Γ(X.left,U))
  let i : Y ⟶ X := Over.homMk hU.fromSpec (sectionAlgebra_fromSpec (A := X) U hU)
  have hk := curve_open_dimension X dim U hU
  obtain ⟨t,w,hw,ht,ha,hlin,f,hf,hf0,hprim,hord⟩ := transcendental_generated_curve_order
    (ambientEval U x hu) (arcSectionPoint_not_descend U hU x hu hx)
    m n d e σ P split A₀ C₀ p good₀ A Bfac iso orth ff polar main hdense Cfac hgfac
    B₀ iso₀ rat R transport πk log₀ norm₀ trans π ProdA proj hprod φ fac sq
    (i ≫ morph) c hzero proper hk hC (generated_open X A₀ morph U hU ⟨_,hu⟩ gen)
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
  · unfold v
    rw [hw]
    exact arcSectionPoint U hU x hu
  · rw [hev,hw]
    exact ht
  · intro a
    simp only [hev]
    exact ha a
  · simp only [hev,hw]
    exact hlin
  · simp only [v,Category.assoc]
    exact hprim

end Q484.Curve
