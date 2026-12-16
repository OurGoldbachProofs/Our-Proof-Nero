import Q484.Curve.SchemePositiveOrder
import Q484.Curve.ModelBaseObject
import Q484.Curve.ModelProductBase
import Q484.Curve.ModelEtaleBase
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] schemePointZariski pointZariski
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
variable {F K L : Type}  [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] 
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 4000000 in
theorem scheme_model_order [CharZero F] [Algebra ℚ L] [IsAlgClosed F] 
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (dim : topologicalKrullDim X.left ≤ 1)
    (x : Over.mk (fieldSpecMap F L) ⟶ X)
    (hx : ¬ ∃ r : fieldSource F ⟶ X, fieldPointArrow F L ≫ r = x)
    {I : Type} [Fintype I] (e : I → ℕ)
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (B₀ : AbelianVariety k) (Bfac : I → AbelianVariety k) {g : ℕ}
    (C₀ : (modelBaseObject B₀ F).parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : (modelBaseObject B₀ F).goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L]
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (positive : ∀ i, 0 < Module.finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    (fg : ∀ i, Module.Finite ℤ ↥(fieldEndRing (modelBaseObject (Bfac i) F) F))
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (log₀ : (modelBaseObject B₀ F).points →+ (Fin g → L)) (norm₀ : (modelBaseObject B₀ F).normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (P : AbelianVariety k) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B₀.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (morph : X ⟶ (modelBaseObject B₀ F).variety)
    (c : E) (hzero : c ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x))))
    (proper : Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x))) ≠ ⊤)
    (hC : IsAffineOpen C₀.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : (modelBaseObject B₀ F).points) - Additive.ofMul (z.2 ≫ morph)) : Set (modelBaseObject B₀ F).points)) :
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (t : Γ(X.left,U))
      (v : L → (Over.mk (fieldSpecMap F L) ⟶ X))
      (hv : ∀ z, (v z).left (⊥ : PrimeSpectrum L) ∈ U),
      v 0 = x ∧ Transcendental F (sectionValue U t (v 0).left (hv 0)) ∧
      (∀ a, AnalyticAt L (fun z => sectionValue U a (v z).left (hv z)) 0) ∧
      ((fun z => sectionValue U t (v z).left (hv z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t (v 0).left (hv 0) + z) ∧
      ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      ambientLogPrimitive (modelBaseObject B₀ F).trivialExtension C₀
        (fun z => Additive.ofMul (v z ≫ morph)) trans.toLinearMap c f ∧
      (ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x)))) (localIntegralTaylor f) 1 ∨
        ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F) x)))) (localIntegralTaylor f) 2) := by





  classical

  let πk := fun i (b : Fin (e i)) => φ ≫ ρ ⟨i,b⟩
  let π := fun i (b : Fin (e i)) => (Over.pullback (fieldSpecMap k F)).map (πk i b)
  letI hm : ∀ i b, IsMonHom (πk i b) := fun i b => by unfold πk; infer_instance
  letI hπ : ∀ i b, IsMonHom (π i b) := fun i b => by unfold π; infer_instance
  letI hr : ∀ j, IsMonHom ((Over.pullback (fieldSpecMap k F)).map (ρ j)) := fun j => by infer_instance
  obtain ⟨hf,hi,hs,he⟩ := model_etale_base F B₀ P φ
  letI hinv : ∀ i, IsMonHom (modelBaseIso (Bfac i) F).inv := fun i => by
    change IsMonHom (𝟙 (ambientBase (Bfac i).variety F))
    infer_instance
  refine scheme_positive_order X dim x hx e (modelBaseObject B₀ F) C₀ p good₀
    (fun i => modelBaseObject (Bfac i) F) Bfac (fun i => modelBaseIso (Bfac i) F)
    orth ff polar main hdense B₀ (modelBaseIso B₀ F) positive simple fg πk log₀ norm₀ trans π
    (modelBaseObject P F) (fun j => (Over.pullback (fieldSpecMap k F)).map (ρ j))
    (modelProductBase F (fun j : Σ i, Fin (e i) => Bfac j.1) P ρ h)
    ((Over.pullback (fieldSpecMap k F)).map φ) ?_ ?_ morph c hzero proper hC gen
  · intro i b
    exact ((Over.pullback (fieldSpecMap k F)).map_comp φ (ρ ⟨i,b⟩)).symm
  · intro i b
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end Q484.Curve


