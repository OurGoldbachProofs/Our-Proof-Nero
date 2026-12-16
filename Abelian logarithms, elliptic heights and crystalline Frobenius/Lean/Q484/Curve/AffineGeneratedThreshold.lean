import Q484.Curve.GeneratedThreshold
import Q484.Curve.ArcThroughPoint
import Q484.Curve.BasicOpenField
import Q484.Curve.TensorNoetherian
import Q484.Curve.AffineGeneratedCurveOrder
import Q484.Curve.TranscendentalParameter
import Q484.Geometry.LocalNorm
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
theorem affine_generated_threshold [CharZero F] [Algebra ℚ L] [IsAlgClosed F] 
    {T : Type} [CommRing T] [IsDomain T] [Algebra F T] [Algebra.FiniteType F T]
    (x : T →ₐ[F] L) (hx : ¬ ∃ r : T →ₐ[F] F, ∀ a, x a = algebraMap F L (r a))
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
    (c : E) (hzero : c ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))))
    (proper : Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ≠ ⊤)
    (hk : Algebra.trdeg F (FractionRing T) ≤ 1)
    (hC : IsAffineOpen C₀.U)
    [IsIntegral A₀.variety.left]
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ Over.mk (chartBase F T)) × (fieldSource F ⟶ Over.mk (chartBase F T)) =>
      (Additive.ofMul (z.1 ≫ morph) : A₀.points) - Additive.ofMul (z.2 ≫ morph)) : Set A₀.points)) :
    ∃ (t : T) (v : L → T →ₐ[F] L), v 0 = x ∧ Transcendental F (x t) ∧
      (∀ a, AnalyticAt L (fun z => v z a) 0) ∧
      ((fun z => v z t) =ᶠ[𝓝 0] fun z => x t + z) ∧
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
  obtain ⟨t,ht⟩ := arc_transcendental x hx
  obtain ⟨w,hw,ha,hlin⟩ := arc_through_point x hk t ht
  have hwt : Transcendental F (w 0 t) := by rw [hw]; exact ht
  have hwlin : (fun z => w z t) =ᶠ[𝓝 0] fun z => w 0 t + z := by rw [hw]; exact hlin
  let X := Over.mk (chartBase F T)
  letI : AlgebraicGeometry.IsIntegral X.left := by
    change AlgebraicGeometry.IsIntegral (Spec (.of T))
    infer_instance
  letI := tensor_noetherian F T
  letI : LocallyOfFiniteType X.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap F T)))
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI : CharZero (FractionRing T) := charZero_of_injective_algebraMap
    (algebraMap F (FractionRing T)).injective
  obtain ⟨hinj,D,hD⟩ := generic_affine_point (w 0) hk t hwt
  obtain ⟨U,⟨b,hb,rfl⟩,hU,_,hopen⟩ := diagonal_uniform_open hk D t hD A₀ C₀ morph
  obtain ⟨v,he,hv,hs,⟨S,hS,han⟩,hvlin⟩ := basic_curve_germ w ha t hwt hwlin b hb
    ((map_ne_zero_iff _ hinj).mpr hb)
  let U : X.left.Opens := PrimeSpectrum.basicOpen b
  letI : Algebra F Γ(Spec (.of T), PrimeSpectrum.basicOpen b) := sectionAlgebra (A := X) U
  letI : IsDomain Γ(X.left,U) := basicOpenDomain b hb
  letI : CharZero (FractionRing Γ(X.left,U)) := charZero_of_injective_algebraMap
    (algebraMap F (FractionRing Γ(X.left,U))).injective
  obtain ⟨Y,pro,hft,hi,⟨pow⟩⟩ := curve_power X g
  let y' : L → A₀.trivialExtension.ambientPoints L :=
    fun z => Additive.ofMul (basicChartPoint (v z) ≫ morph)
  refine ⟨t,v,he.self_of_nhds.trans hw,ht,?_,?_,b,hb,?_⟩
  · intro r
    apply (ha r).congr
    filter_upwards [he] with z hz
    exact congrArg (fun u : T →ₐ[F] L => u r) hz.symm
  · filter_upwards [he,hlin] with z hz hl
    rw [hz]
    exact hl
  exact generated_threshold_order (K := FractionRing Γ(X.left,U))
    X U (fun z => basicChartPoint (v z)) hv (affineConst U t) hs S hS han (affineConst U t)
    hvlin m n d e σ P split A₀ C₀ p good₀ A Bfac iso orth ff polar main hdense Cfac hgfac
    B₀ iso₀ rat R transport πk log₀ norm₀ trans π ProdA proj hprod φ fac sq
    hU morph y' (fun _ => rfl) c hzero proper (basicOpenTrdeg F b hb hk) hC pro pow gen hopen

end Q484.Curve
