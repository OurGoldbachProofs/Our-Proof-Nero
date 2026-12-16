import Q484.Readout.SectionDirection
import Q484.TangentBase.Basis

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Mixed
open Q484.Geometry Q484.Local Q484.Spread Q484.TangentBase Q484.Readout

set_option maxHeartbeats 2600000

section
variable {K : Type} [Field K] {A : AbelianVariety K} {E : VectorExtension A}
private theorem comp_translation {S : Scheme.{0}} {Y Z : Over S} [GrpObj Y]
    (t : Z ⟶ Y) (x : schemePoints Y (Over.mk (𝟙 S))) :
    let p : Y ⟶ Over.mk (𝟙 S) := Over.homMk Y.hom (Category.comp_id _)
    t ≫ pointTranslation x =
      (t ≫ p ≫ x.toMul) * t := by
  let p : Y ⟶ Over.mk (𝟙 S) := Over.homMk Y.hom (Category.comp_id _)
  change t ≫ ((p ≫ x.toMul) * 𝟙 Y) = (t ≫ p ≫ x.toMul) * t
  rw [MonObj.comp_mul, Category.comp_id]

private theorem tangentPoint_translation_aux {L : Type} [NontriviallyNormedField L] [Algebra K L]
    {B : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B] {o : fieldSource K ⟶ B}
    (x : fieldRows B L)
    (v : lieSpace B o)
    (w : lieSpace (ambientBase B L) (baseOrigin L o))
    (hp : tangentPoint w ≫ baseProj B L =
      Spec.map (CommRingCat.ofHom (dualScalarMap K L)) ≫ tangentPoint v) :
    tangentPoint w ≫ (pointTranslation (ambientAddEquiv B L x)).left ≫
      baseProj B L = (dualTranslate x.toMul (invariantTangent v)).left := by
  let e := (Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv (dualFieldSource L) B
  let t := invariantTangent w
  let p : ambientBase B L ⟶ fieldSource L :=
    Over.homMk (ambientBase B L).hom (Category.comp_id _)
  have hconst : e.symm (t ≫ p ≫ ambientBasePoint x.toMul) = dualChartProj K L ≫ x.toMul := by
    apply Over.OverMorphism.ext
    change (t.left ≫ (ambientBase B L).hom ≫ (ambientBasePoint x.toMul).left) ≫
      pullback.fst B.hom (fieldSpecMap K L) = dualProjection L ≫ x.toMul.left
    rw [Category.assoc, Category.assoc, ambientBasePoint_fst, ← Category.assoc, Over.w] <;> rfl
  have ht : e.symm t = dualChartScalar K L ≫ invariantTangent v :=
    by apply Over.OverMorphism.ext; exact hp
  have h : e.symm (t ≫ pointTranslation (ambientAddEquiv B L x)) =
      dualTranslate x.toMul (invariantTangent v) := by
    rw [comp_translation]
    exact (dualForget_mul (B := B) (t ≫ p ≫ ambientBasePoint x.toMul) t).trans
      (congrArg₂ (· * ·) hconst ht)
  rw [← Category.assoc]
  exact congrArg (fun a : dualChartSource K L ⟶ B => a.left) h


variable {L : Type} [NontriviallyNormedField L] [Algebra K L]
private theorem sectionTranslatedPoint (x y : fieldRows E.total L) :
    ambientBasePoint y.toMul ≫ pointTranslation (ambientAddEquiv E.total L x) =
      ambientBasePoint (x + y).toMul := by
  exact (pointTranslation_apply (ambientAddEquiv E.total L x)
    (ambientAddEquiv E.total L y)).trans
    (congrArg Additive.toMul (map_add (ambientAddEquiv E.total L) x y).symm)

variable {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (x : fieldRows E.total L) (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (s : Γ(E.total.left, C.U))

private theorem translatedOrigin :
    baseOrigin L E.origin ≫ pointTranslation (ambientAddEquiv E.total L x) =
      ambientBasePoint x.toMul := by
  have he := sectionTranslatedPoint (E := E) x 0
  rw [add_zero] at he
  have hz : baseOrigin L E.origin = ambientBasePoint (0 : fieldRows E.total L).toMul := by
    rw [Q484.Local.baseOrigin_one]
    exact (congrArg Additive.toMul (map_zero (ambientAddEquiv E.total L))).symm
  rw [hz]
  exact he

noncomputable def translatedSectionChartL
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (s : Γ(E.total.left, C.U)) :
    RegularChart (ambientBase E.total L) (baseOrigin L E.origin) Unit :=
  let D : RegularChart E.total base Unit := ⟨C.U, C.he, fun _ => s⟩
  let T := pointTranslation (ambientAddEquiv E.total L x)
  { U := T.left ⁻¹ᵁ (baseChart L D).U
    he := by
      change pointSupport _ (baseOrigin L E.origin ≫ T) ∈ (baseChart L D).U
      rw [translatedOrigin (E := E) x]
      exact (baseChart_mem L D _).mpr hx
    coord := fun _ => T.left.app (baseChart L D).U ((baseChart L D).coord ()) }

theorem translatedSection_evalL (z : fieldRows E.total L)
    (hz : pointSupport _ (ambientAddEquiv E.total L z).toMul ∈
      (translatedSectionChartL C x hx s).U) :
    ∃ h : (x + z).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
      (translatedSectionChartL C x hx s).evalK (ambientAddEquiv E.total L z).toMul hz () =
        sectionValue C.U s (x + z).toMul.left h := by
  let D : RegularChart E.total base Unit := ⟨C.U, C.he, fun _ => s⟩
  let T := pointTranslation (ambientAddEquiv E.total L x)
  let b := (translatedSectionChartL C x hx s).evalK (ambientAddEquiv E.total L z).toMul hz ()
  have hh : ∃ hm : pointSupport _ (ambientBasePoint z.toMul ≫ T) ∈ (baseChart L D).U,
      b = (baseChart L D).evalK (ambientBasePoint z.toMul ≫ T) hm () := ⟨hz, rfl⟩
  unfold T at hh
  rw [sectionTranslatedPoint (E := E)] at hh
  obtain ⟨hm, he⟩ := hh
  have hy := (baseChart_mem L D _).mp hm
  exact ⟨hy, he.trans (baseChart_eval L D _ hy hm ())⟩


end
set_option backward.isDefEq.respectTransparency false
theorem sectionDirectionDerivationsL {K : Type} [Field K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c) :
    letI := (sectionConstants C).toAlgebra
    ∃ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
    ∀ (L : Type) [NontriviallyNormedField L] [Algebra K L] (y : fieldRows E.total L) (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      (s : Γ(E.total.left,C.U)) (i : Fin n),
      Lie.eval _ _ (baseTangentBasis L c good i)
        ((translatedSectionChartL C y hy s).germ ()) =
      sectionValue C.U (D i s) y.toMul.left hy := by
  letI := (sectionConstants C).toAlgebra
  choose v hv using standardTangent_projection c good
  choose D hD using fun i => invariantBaseDerivation C hU rfl (v i)
  refine ⟨D, ?_⟩
  intro L _ _ y hy s i
  let w := (baseCoordinates L c good).symm (Pi.single i 1)
  let f := (pointTranslation (ambientAddEquiv E.total L y)).left ≫ baseProj E.total L
  obtain ⟨φ, hφ, hs⟩ := hD i L y.toMul hy
  have he : Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = tangentPoint w ≫ f :=
    hφ.trans (tangentPoint_translation_aux (B := E.total) (o := E.origin) y (v i) w (hv i L)).symm
  have hm : f (pointSupport _ (baseOrigin L E.origin)) ∈ C.U :=
    (translatedSectionChartL C y hy s).he
  have hw : baseTangentBasis L c good i = w := by
    change (baseCoordinates L c good).symm (Pi.basisFun L (Fin n) i) = w
    rw [Pi.basisFun_apply]
  rw [hw]
  exact (invariantBase_germ w C.U hU f hm φ he s).trans (hs s)


end Q484.Mixed
