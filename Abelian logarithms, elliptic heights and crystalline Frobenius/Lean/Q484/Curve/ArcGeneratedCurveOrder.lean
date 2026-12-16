import Q484.Curve.AffineGeneratedCurveOrder
import Q484.Curve.ArcCoordinate
import Q484.Curve.IntegralReparam
import Q484.Curve.PrimitiveReparam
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
theorem arc_generated_curve_order [CharZero F] [Algebra ℚ L] [IsAlgClosed F] 
    {T : Type} [CommRing T] [IsDomain T] [Algebra F T] [Algebra.FiniteType F T]
    [CompleteSpace E]
    (x : L → T →ₐ[F] L) (ha : ∀ a, AnalyticAt L (fun z => x z a) 0)
    (s : T) (hs : Transcendental F (x 0 s))
    (t : T) (ht : deriv (fun z => x z t) 0 ≠ 0)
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
    (morph : Over.mk (chartBase F T) ⟶ A₀.variety)
    (y : L → A₀.trivialExtension.ambientPoints L) (ey : ∀ z, (y z).toMul = basicChartPoint (x z) ≫ morph)
    (c : E) (hzero : c ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))))
    (proper : Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ≠ ⊤)
    (hk : Algebra.trdeg F (FractionRing T) ≤ 1)
    (hC : IsAffineOpen C₀.U)
    [IsIntegral A₀.variety.left]
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ Over.mk (chartBase F T)) × (fieldSource F ⟶ Over.mk (chartBase F T)) =>
      (Additive.ofMul (z.1 ≫ morph) : A₀.points) - Additive.ofMul (z.2 ≫ morph)) : Set A₀.points)) :
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      ambientLogPrimitive A₀.trivialExtension C₀ y trans.toLinearMap c f ∧
      (ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 ∨
        ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 2) := by
  obtain ⟨u,v,hu,hv,huv,hav,hdv,ha',ht',hlin⟩ := arc_coordinate x ha hk s hs t ht
  obtain ⟨f,hf,hf0,hprim,hord⟩ := affine_generated_curve_order
    (fun z => x (u z)) ha' t ht' hlin m n d e σ P split
    A₀ C₀ p good₀ A Bfac iso orth ff polar main hdense Cfac hgfac
    B₀ iso₀ rat R transport πk log₀ norm₀ trans π ProdA proj hprod φ fac sq
    morph (y ∘ u) (fun z => ey (u z)) c hzero proper hk hC gen
  obtain ⟨f',hprim',hf',hf0',htay⟩ := ambientLogPrimitive_reparam hprim hu hv huv hf hav
  refine ⟨f',hf',hf0'.trans hf0,hprim',?_⟩
  rw [htay]
  exact integral_reparam _ f v hf hav hv hdv (by rw [hf0]; exact hzero) hord

end Q484.Curve
