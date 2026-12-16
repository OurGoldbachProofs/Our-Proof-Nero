import Q484.Curve.SchemeBasisThreshold
import Q484.Curve.ArcEvalSub
import Q484.Curve.CpBasisLog
import Q484.Curve.IntegralGerm
import Q484.Rank.ComplexPadic

namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] schemePointZariski pointZariski
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
set_option maxRecDepth 4000
private theorem unpackThreshold {a b c : Prop} (h : a ∧ b) (k : a → b → c) : c := k h.1 h.2
private theorem transferActualThreshold {L E : Type*} [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [NormedAddCommGroup E] [NormedSpace L E] [CompleteSpace E]
    {f g : L → E} (hf : AnalyticAt L f 0) (he : f =ᶠ[𝓝 0] g)
    {V : Submodule L E} {Q : Prop}
    (h : (ExactIntegralOrder V (localIntegralTaylor f) 1 ∨ ExactIntegralOrder V (localIntegralTaylor f) 2) ∧
      (Q → ExactIntegralOrder V (localIntegralTaylor f) 1)) :
    AnalyticAt L g 0 ∧
    (ExactIntegralOrder V (localIntegralTaylor g) 1 ∨ ExactIntegralOrder V (localIntegralTaylor g) 2) ∧
    (Q → ExactIntegralOrder V (localIntegralTaylor g) 1) := by
  refine ⟨hf.congr he,?_⟩
  rw [← localIntegralTaylor_congr he]
  exact h

set_option Elab.async false in
set_option maxHeartbeats 350000 in
theorem scheme_basis_threshold_cp {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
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
    ∃ C₀ : (modelBaseObject B₀ F).parameters (Fin g),
      ∃ good₀ : (modelBaseObject B₀ F).goodParameters C₀, IsAffineOpen C₀.U ∧
      (∀ v i, Lie.eval (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin v (C₀.germ i) =
        b.repr v i) ∧
    let A₀ := modelBaseObject B₀ F
    let H := cpBasisLog A₀ b p
    let log₀ := A₀.basisLog b p (PadicComplex p)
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
    ∃ (V : X.left.Opens) (hV : IsAffineOpen V) (hv : x.left (⊥ : PrimeSpectrum (PadicComplex p)) ∈ V),
    letI : Nonempty V := ⟨⟨_,hv⟩⟩
    letI : IsDomain Γ(X.left,V) := Function.Injective.isDomain
      (X.left.germToFunctionField V).hom (X.left.germToFunctionField_injective V)
    let T := Γ(X.left,V)
    let i : Over.mk (chartBase F T) ⟶ X :=
      Over.homMk hV.fromSpec (sectionAlgebra_fromSpec (A := X) V hV)
    ∃ (t : T) (v : (PadicComplex p) → T →ₐ[F] (PadicComplex p)),
      v 0 = ambientEval V x hv ∧ basicChartPoint (v 0) ≫ i = x ∧
      Transcendental F (v 0 t) ∧
      (∀ a, AnalyticAt (PadicComplex p) (fun z => v z a) 0) ∧
      ((fun z => v z t) =ᶠ[𝓝 0] fun z => v 0 t + z) ∧
    let morph := i ≫ morph
    ∃ (b : T) (hb : b ≠ 0),
    let X := Over.mk (chartBase F T)
    let U : X.left.Opens := PrimeSpectrum.basicOpen b
    letI : Algebra F Γ(X.left,U) := sectionAlgebra (A := X) U
    letI : IsDomain Γ(X.left,U) := basicOpenDomain b hb
    let K := FractionRing Γ(X.left,U)
    let y : (PadicComplex p) → A₀.trivialExtension.ambientPoints (PadicComplex p) :=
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
    let f := fun z => trans (H (y z))
    AnalyticAt (PadicComplex p) f 0 ∧
    (ExactIntegralOrder (Submodule.span (PadicComplex p) (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder (Submodule.span (PadicComplex p) (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (Submodule.span K (Set.range (fun b p => pull ((LinearMap.proj p).comp (stackedProjection n d e σ a T Jbase j b))))) *
        (a j - m j.1 * n j.1) → ExactIntegralOrder (Submodule.span (PadicComplex p) (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1) := by
  classical
  let A := modelBaseObject B₀ F
  let H := cpBasisLog A b p
  let c := trans (H (Additive.ofMul (x ≫ morph)))
  letI : CompleteSpace E := FiniteDimensional.complete (PadicComplex p) E
  have result := scheme_basis_threshold X dim x hx e B₀ Bfac b p orth ff polar main
    (complexPadic_dense p) positive simple fg trans P ρ h φ morph c hzero proper gen
  refine Exists.elim result (fun C more => ?_)
  refine Exists.elim more (fun hC more => ?_)
  refine unpackThreshold more (fun haff more => ?_)
  refine unpackThreshold more (fun hn more => ?_)
  refine Exists.elim more (fun d more => ?_)
  refine Exists.elim more (fun Cfac more => ?_)
  refine Exists.elim more (fun hgfac more => ?_)
  refine Exists.elim more (fun D more => ?_)
  refine Exists.elim more (fun hd more => ?_)
  letI := hd
  refine Exists.elim more (fun ha more => ?_)
  letI := ha
  refine Exists.elim more (fun hc more => ?_)
  letI := hc
  refine Exists.elim more (fun hfd more => ?_)
  letI := hfd
  refine Exists.elim more (fun R more => ?_)
  refine Exists.elim more (fun m more => ?_)
  refine Exists.elim more (fun Pm more => ?_)
  refine Exists.elim more (fun rat more => ?_)
  refine unpackThreshold more (fun hP more => ?_)
  refine unpackThreshold more (fun transport more => ?_)
  refine unpackThreshold more (fun hrank more => ?_)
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
  refine unpackThreshold more (fun hv0 more => ?_)
  refine unpackThreshold more (fun hx0 more => ?_)
  refine unpackThreshold more (fun ht more => ?_)
  refine unpackThreshold more (fun han more => ?_)
  refine unpackThreshold more (fun hlin more => ?_)
  refine Exists.elim more (fun r more => ?_)
  refine Exists.elim more (fun hr more => ?_)
  let Xaff := Over.mk (chartBase F Γ(X.left,V))
  let U : Xaff.left.Opens := PrimeSpectrum.basicOpen r
  letI : Algebra F Γ(Xaff.left,U) := sectionAlgebra (A := Xaff) U
  letI : IsDomain Γ(Xaff.left,U) := basicOpenDomain r hr
  let K := FractionRing Γ(Xaff.left,U)
  refine Exists.elim more (fun pull more => ?_)
  refine unpackThreshold more (fun hinj more => ?_)
  refine unpackThreshold more (fun hmap more => ?_)
  refine Exists.elim more (fun a more => ?_)
  refine Exists.elim more (fun T more => ?_)
  refine unpackThreshold more (fun hT more => ?_)
  refine unpackThreshold more (fun hdim more => ?_)
  refine unpackThreshold more (fun hdimD more => ?_)
  refine unpackThreshold more (fun hg more => ?_)
  refine Exists.elim more (fun J more => ?_)
  refine unpackThreshold more (fun hJ more => ?_)
  refine Exists.elim more (fun f more => ?_)
  refine unpackThreshold more (fun hf more => ?_)
  refine unpackThreshold more (fun _ more => ?_)
  refine unpackThreshold more (fun hcompat more => ?_)
  refine ⟨C,hC,haff,hn,d,Cfac,hgfac,D,hd,ha,hc,hfd,R,m,Pm,rat,hP,transport,hrank,
    n,σ,hσ,split,V,hV,hv,t,v,hv0,hx0,ht,han,hlin,r,hr,pull,hinj,hmap,a,T,hT,hdim,
    hdimD,hg,J,hJ,?_⟩
  have hprim := hcompat.1


  let i : Over.mk (chartBase F Γ(X.left,V)) ⟶ X :=
    Over.homMk hV.fromSpec (sectionAlgebra_fromSpec (A := X) V hV)
  let y : PadicComplex p → A.trivialExtension.ambientPoints (PadicComplex p) :=
    fun z => Additive.ofMul (basicChartPoint (v z) ≫ i ≫ morph)
  have hy : y 0 = Additive.ofMul (x ≫ morph) := by
    unfold y
    rw [← Category.assoc,hx0]
  have hp : ambientLogPrimitive A.trivialExtension C y trans.toLinearMap
      (trans.toLinearMap (H (y 0))) f := by
    rw [hy]
    exact hprim
  have germ := (cpBasisLog_spec A b p).2.2 C hC hn
  have he : f =ᶠ[𝓝 0] fun z => trans (H (y z)) :=
    germ.primitive p (A.trivial_goodParameters C hC) (x := y) (T := trans.toLinearMap)
      (arc_eval_sub_tendsto V hV v han A morph) hp
  exact transferActualThreshold hf he more

end Q484.Curve
