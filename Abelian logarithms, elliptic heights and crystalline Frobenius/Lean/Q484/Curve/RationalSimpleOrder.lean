import Q484.Curve.ModelOneThreshold
import Q484.Curve.MordellWeilRanks
import Q484.Curve.RationalStackedThreshold
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option maxRecDepth 3000
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] schemePointZariski pointZariski
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
variable {F K L : Type}  [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] 
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

private theorem unpackOrder {a b c : Prop} (h : a ∧ b) (k : a → b → c) : c := k h.1 h.2

set_option maxHeartbeats 1200000 in
theorem rational_simple_order [CharZero F] [Algebra ℚ L] [IsAlgClosed F] 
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
    let y : L → A₀.trivialExtension.ambientPoints L :=
      fun z => Additive.ofMul (basicChartPoint (v z) ≫ morph)
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive A₀.trivialExtension C₀ y trans.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ w, restrictPoints A₀.trivialExtension.total (fieldPointArrow F L) w = y z - y 0 →
        f z = c + trans (log₀ w))) ∧
    ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 := by
  classical
  have proper := mordell_weil_gap_proper
    (log₀.comp (modelInclusion (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F))) trans gap
  have result := model_one_threshold X dim x hx B₀ C₀ p good₀ ff polar main hdense positive simple fg
      log₀ norm₀ trans morph c hzero proper hC gen
  refine Exists.elim result (fun d more => ?_)
  refine Exists.elim more (fun Cfac more => ?_)
  refine Exists.elim more (fun hgfac more => ?_)
  refine Exists.elim more (fun D more => ?_)
  refine Exists.elim more (fun hD more => ?_)
  letI := hD
  refine Exists.elim more (fun hA more => ?_)
  letI := hA
  refine Exists.elim more (fun hz more => ?_)
  refine Exists.elim more (fun hfd more => ?_)
  letI := hfd
  refine Exists.elim more (fun R more => ?_)
  refine Exists.elim more (fun m more => ?_)
  refine Exists.elim more (fun P more => ?_)
  refine Exists.elim more (fun rat more => ?_)
  refine unpackOrder more (fun hP more => ?_)
  refine unpackOrder more (fun htr more => ?_)
  refine unpackOrder more (fun hr more => ?_)
  refine Exists.elim more (fun n more => ?_)
  refine Exists.elim more (fun σ more => ?_)
  refine Exists.elim more (fun hσ more => ?_)
  letI := hσ
  refine Exists.elim more (fun split more => ?_)
  refine Exists.elim more (fun V more => ?_)
  refine Exists.elim more (fun hV more => ?_)
  refine Exists.elim more (fun hv more => ?_)
  letI : Nonempty V := ⟨⟨_,hv⟩⟩
  letI : IsDomain Γ(X.left,V) := Function.Injective.isDomain
    (X.left.germToFunctionField V).hom (X.left.germToFunctionField_injective V)
  refine Exists.elim more (fun t more => ?_)
  refine Exists.elim more (fun v more => ?_)
  refine unpackOrder more (fun h0 more => ?_)
  refine unpackOrder more (fun hpoint more => ?_)
  refine unpackOrder more (fun ht more => ?_)
  refine unpackOrder more (fun han more => ?_)
  refine unpackOrder more (fun hlin more => ?_)
  refine Exists.elim more (fun b more => ?_)
  refine Exists.elim more (fun hb more => ?_)
  let Xaff := Over.mk (chartBase F Γ(X.left,V))
  let U : Xaff.left.Opens := PrimeSpectrum.basicOpen b
  letI : Algebra F Γ(Xaff.left,U) := sectionAlgebra (A := Xaff) U
  letI : IsDomain Γ(Xaff.left,U) := basicOpenDomain b hb
  let K := FractionRing Γ(Xaff.left,U)
  refine Exists.elim more (fun pull more => ?_)
  refine unpackOrder more (fun hinj more => ?_)
  refine unpackOrder more (fun hmap more => ?_)
  refine Exists.elim more (fun a more => ?_)
  refine Exists.elim more (fun T more => ?_)
  refine unpackOrder more (fun hT more => ?_)
  refine unpackOrder more (fun hd more => ?_)
  refine unpackOrder more (fun hdim more => ?_)
  refine unpackOrder more (fun hg more => ?_)
  refine Exists.elim more (fun J more => ?_)
  refine unpackOrder more (fun hJ more => ?_)
  refine Exists.elim more (fun f more => ?_)
  refine unpackOrder more (fun hf more => ?_)
  refine unpackOrder more (fun hf0 more => ?_)
  refine unpackOrder more (fun hprim more => ?_)
  refine unpackOrder more (fun hboth more => ?_)
  refine ⟨V,hV,hv,t,v,h0,hpoint,ht,han,hlin,f,hf,hf0,hprim,more ?_⟩
  have hgap : finrank ℚ (ℚ ⊗[ℤ] B₀.points) + 2 ≤ g := by
    rw [mordell_weil_rank]
    exact gap
  exact rational_stacked_threshold (F := F) (K := K) (g := g) B₀ (ff (modelBaseObject B₀ F)) D m n d σ (Cfac ()) (hgfac ()) (R ())
    (split ()) a T (fun j => hT ⟨(),j⟩) hd hg (hr ()) (hdim ()) hgap J pull hinj

end Q484.Curve





