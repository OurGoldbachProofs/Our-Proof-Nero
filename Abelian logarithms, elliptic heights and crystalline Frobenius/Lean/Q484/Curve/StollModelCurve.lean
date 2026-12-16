import Q484.Curve.StollModelSubscheme
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {k F K : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    [IsAlgClosure k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Algebra.IsAlgebraic ℚ F]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra F K] [IsAlgClosed K]
    {n : ℕ}

variable (B : AbelianVariety k) (X : Over (Spec (.of k))) (g : X ⟶ B.variety)
local notation "AV" => modelBaseObject B F
local notation "ee" => modelBaseIso B F
local notation "cc" => ambientBase X F
local notation "ff" => stollCurvePoints (ambientBase X F) (modelBaseObject B F)
    (CategoryTheory.Functor.map (Over.pullback (fieldSpecMap k F)) g)

theorem stoll_model_curve_natural (x : fieldSource F ⟶ cc) :
    (modelPointEquiv AV B ee (ff x)).toMul = ambientForgetPoint x ≫ g := by
  change ambientForgetPoint ((x ≫ (Over.pullback (fieldSpecMap k F)).map g) ≫ 𝟙 _) = _
  rw [Category.comp_id]
  apply Over.OverMorphism.ext
  change (x.left ≫ (CategoryTheory.Functor.map (Over.pullback (fieldSpecMap k F)) g).left) ≫
    pullback.fst B.variety.hom (fieldSpecMap k F) =
    (x.left ≫ pullback.fst X.hom (fieldSpecMap k F)) ≫ g.left
  rw [Category.assoc,show (CategoryTheory.Functor.map (Over.pullback (fieldSpecMap k F)) g).left ≫
    pullback.fst B.variety.hom (fieldSpecMap k F) =
    pullback.fst X.hom (fieldSpecMap k F) ≫ g.left from pullback.lift_fst _ _ _,Category.assoc]

theorem stoll_model_curve_stable (σ : F ≃ₐ[k] F) (x : fieldSource F ⟶ cc) :
    letI := modelAction AV B ee
    σ • ff x ∈ Set.range ff := by
  letI := modelAction AV B ee
  let y := galoisArrow σ ≫ ambientForgetPoint x
  refine ⟨ambientBasePoint y,?_⟩
  apply (modelPointEquiv AV B ee).injective
  rw [modelPointEquiv_smul AV B ee]
  apply Additive.toMul.injective
  rw [stoll_model_curve_natural B X g]
  change ambientForgetPoint (ambientBasePoint y) ≫ g =
    galoisArrow σ ≫ (modelPointEquiv AV B ee (ff x)).toMul
  rw [stoll_model_curve_natural B X g,
    show ambientForgetPoint (ambientBasePoint y) = y from (ambientPointEquiv X F).left_inv y]
  exact Category.assoc _ _ _

theorem stoll_model_curve_subscheme (main : allPlacesAbelianLogarithm)
    (chart : (AV).parameters (Fin n)) (good : (AV).goodParameters chart)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : (AV).points →+ (Fin n → K)) (hn : (AV).normalizedLog p chart L)
    (fin : (commonZeros (modelInclusion AV B ee).range ff L K).Finite)
    (twist : letI := modelAction AV B ee
             ∀ σ : F ≃ₐ[k] F, ∃ (_ : Algebra F K) (N : (AV).points →+ (Fin n → K))
               (T : (Fin n → K) →ₗ[K] (Fin n → K)),
               (AV).normalizedLog p chart N ∧ ∀ a, L (σ • a) = T (N a)) :
    ∃ (Z : Over (Spec (.of k))) (i : Z ⟶ B.variety),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      AlgebraicGeometry.IsFinite Z.hom ∧
      ∀ x : B.pointsOver F,
        x ∈ (modelPointEquiv AV B ee ∘ ff) '' commonZeros (modelInclusion AV B ee).range ff L K ↔
        ∃ y : Over.mk (fieldSpecMap k F) ⟶ Z, y ≫ i = x.toMul :=
  stoll_model_subscheme main AV B ee ff chart good p hd L hn fin
    (stoll_model_curve_stable B X g) twist

end Q484.Curve
