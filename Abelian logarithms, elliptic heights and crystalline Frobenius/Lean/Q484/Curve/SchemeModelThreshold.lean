import Q484.Curve.SchemePositiveThreshold
import Q484.Curve.ModelBaseObject
import Q484.Curve.ModelProductBase
import Q484.Curve.ModelEtaleBase
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] schemePointZariski pointZariski
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
variable {F K L : Type}  [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] 
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 4000000 in
theorem scheme_model_threshold [CharZero F] [Algebra ℚ L] [IsAlgClosed F] 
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
    let A₀ := modelBaseObject B₀ F
    let A := fun i => modelBaseObject (Bfac i) F
    let iso := fun i => modelBaseIso (Bfac i) F
    let iso₀ := modelBaseIso B₀ F
    let π := fun i (b : Fin (e i)) => (Over.pullback (fieldSpecMap k F)).map (φ ≫ ρ ⟨i,b⟩)
    letI : ∀ i b, IsMonHom (π i b) := fun i b => by unfold π; infer_instance
    ∃ (d : I → ℕ) (Cfac : ∀ j, (A j).parameters (Fin (d j)))
      (hgfac : ∀ j, (A j).goodParameters (Cfac j)),
    ∃ (D : I → Type) (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra ℚ (D i))
      (_ : ∀ i, CharZero (D i)) (_ : ∀ i, FiniteDimensional ℚ (D i))
      (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j),
    ∃ (m : I → ℕ) (P : ∀ i, Basis (Fin (m i)) (D i) (Fin (m i) → D i))
      (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] (Fin (m j) → D j)),
    (∀ i, P i = Pi.basisFun (D i) (Fin (m i))) ∧
    (∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v) ∧
    (∀ j, finrank ℚ (ℚ ⊗[ℤ] (Bfac j).points) = m j * finrank ℚ (D j)) ∧
    ∃ (n : I → ℕ) (σ : I → Type) (_ : ∀ i, Fintype (σ i))
      (split : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F)),
    ∃ (V : X.left.Opens) (hV : IsAffineOpen V) (hv : x.left (⊥ : PrimeSpectrum L) ∈ V),
    letI : Nonempty V := ⟨⟨_,hv⟩⟩
    letI : IsDomain Γ(X.left,V) := Function.Injective.isDomain
      (X.left.germToFunctionField V).hom (X.left.germToFunctionField_injective V)
    let T := Γ(X.left,V)
    let i : Over.mk (chartBase F T) ⟶ X :=
      Over.homMk hV.fromSpec (sectionAlgebra_fromSpec (A := X) V hV)
    ∃ (t : T) (v : L → T →ₐ[F] L),
      v 0 = ambientEval V x hv ∧ basicChartPoint (v 0) ≫ i = x ∧
      Transcendental F (v 0 t) ∧
      (∀ a, AnalyticAt L (fun z => v z a) 0) ∧
      ((fun z => v z t) =ᶠ[𝓝 0] fun z => v 0 t + z) ∧
    let morph := i ≫ morph
    ∃ (b : T) (hb : b ≠ 0),
    let X := Over.mk (chartBase F T)
    let U : X.left.Opens := PrimeSpectrum.basicOpen b
    letI : Algebra F Γ(X.left,U) := sectionAlgebra (A := X) U
    letI : IsDomain Γ(X.left,U) := basicOpenDomain b hb
    let K := FractionRing Γ(X.left,U)
    let y : L → A₀.trivialExtension.ambientPoints L :=
      fun z => Additive.ofMul (basicChartPoint (v z) ≫ morph)
    ∃ pull : Module.Dual F (Fin g → F) →ₗ[F] Module.Dual K (Derivation F K K),
    Function.Injective pull ∧ IsMapDifferential X U (affineConst U t) A₀ C₀ morph pull ∧
    ∃ (a : (Σ i, σ i) → ℕ)
      (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F)),
    (∀ (j : Σ i, σ i) (b : Fin (a j))
        (g : (Bfac j.1).variety ⟶ (Bfac j.1).variety) [IsMonHom g],
      (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩) *
        (A j.1).trivialExtension.coordinateMatrix (Cfac j.1)
          ((A j.1).trivial_goodParameters (Cfac j.1) (hgfac j.1))
          ((Cfac j.1).pull (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g))) =
      split j.1 ((1 : F) ⊗ₜ[ℚ] R j.1 (rationalTensor (fieldEndRing (Bfac j.1) F)
        (fieldEnd (Bfac j.1) F g))) j.2 * (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩)) ∧
    (∀ i, d i = ∑ s, n i * a ⟨i,s⟩) ∧
    (∀ i, finrank ℚ (D i) = Fintype.card (σ i) * n i ^ 2) ∧
    (g = ∑ i, e i * d i) ∧
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive A₀.trivialExtension C₀ y trans.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ w, restrictPoints A₀.trivialExtension.total (fieldPointArrow F L) w = y z - y 0 →
        f z = c + trans (log₀ w))) ∧
    (ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (Submodule.span K (Set.range (fun b p => pull ((LinearMap.proj p).comp (stackedProjection n d e σ a T Jbase j b))))) *
        (a j - m j.1 * n j.1) → ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1) := by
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
  refine scheme_positive_threshold X dim x hx e (modelBaseObject B₀ F) C₀ p good₀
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




