import Q484.Curve.StollHomFinite
import Q484.Curve.SigmaSplitActual
import Q484.Curve.StollRRSections
import Q484.Curve.CpBasisLog
import Q484.Rank.ComplexPadic
import Q484.Curve.StollStrongAlgebraic
import Q484.Curve.StollLogClosure
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

private noncomputable def stollAuxAlgebra (F L : Type) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Field L] [CharZero L] [IsAlgClosed L] : Algebra F L :=
  (IsAlgClosed.lift : F →ₐ[ℚ] L).toRingHom.toAlgebra

variable {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    [IsAlgClosure k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Algebra.IsAlgebraic ℚ F]
    [Algebra F ℂ]
    {n : ℕ}

variable (B : AbelianVariety k) (X : Over (Spec (.of k))) (g : X ⟶ B.variety)
local notation "AV" => modelBaseObject B F
local notation "ee" => modelBaseIso B F
local notation "cc" => ambientBase X F
local notation "ff" => stollCurvePoints (ambientBase X F) (modelBaseObject B F)
    (CategoryTheory.Functor.map (Over.pullback (fieldSpecMap k F)) g)

attribute [local instance] AbelianVariety.ambientTopology
theorem stoll_ambient_cp (main : allPlacesAbelianLogarithm)
    (U : B.variety.left.Opens)
    (h : pointSupport (AV).variety (AV).origin ∈ (pullback.fst B.variety.hom (fieldSpecMap k F)) ⁻¹ᵁ U)
    (s : Fin n → Γ(B.variety.left,U))
    (good : (AV).goodParameters (stollBaseChart B U h s))
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    [IsProper (cc).hom] [IsIntegral (cc).left]
    (hxC : topologicalKrullDim (cc).left ≤ 1)
    (gen : ∀ (Z : Over (Spec (.of F))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ (AV).variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource F ⟶ Z, z ≫ i = (ff x - ff y).toMul) → Surjective i.left)
    [Algebra F (cc).left.functionField]
    [∀ x : fieldSource F ⟶ cc, IsDiscreteValuationRing (stollStalk cc x)]

    [∀ x : fieldSource F ⟶ cc, IsScalarTower F (stollStalk cc x) (cc).left.functionField]
    (uniformizer : ∀ x : fieldSource F ⟶ cc, stollStalk cc x) (irr : ∀ x, Irreducible (uniformizer x))
    (rr : ∃ genus : ℤ, ∀ D, stollDegree D + 1 - genus ≤ (finrank F (stollSections cc uniformizer irr D) : ℤ))
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (period : ∀ P : AbelianVariety F, ∃ (d : ℕ) (b : Basis (Fin d) F
      (lieSpace P.variety P.origin)), Nonempty (SigmaExponential P b))
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ B.points)]
    (rank : finrank ℚ (TensorProduct ℤ ℚ B.points) + 2 ≤ n)
    (projective : ∀ Y : AbelianVariety F, ∃ (J : Type) (_ : Fintype J) (v : Y.points → J → F),
      stollProjectiveEmbedding Y v) :
    ∃ (Z : Over (Spec (.of k))) (i : Z ⟶ B.variety),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      AlgebraicGeometry.IsFinite Z.hom ∧
      ∀ (q : ℕ) [Fact q.Prime] (embedding : F →+* PadicComplex q),
        letI := embedding.toAlgebra
        ∀ (basis : Basis (Fin n) F (lieSpace (AV).variety (AV).origin)) (a : (AV).points),
          a ∈ Set.range ff →
          (restrictPoints (AV).variety (fieldPointArrow F (PadicComplex q)) a ∈
            closure (restrictPoints (AV).variety (fieldPointArrow F (PadicComplex q)) ''
              ((modelInclusion AV B ee).range : Set (AV).points)) ∨
          (AV).basisLog basis q (PadicComplex q) a ∈ closure ((AV).basisLog basis q (PadicComplex q) ''
            ((modelInclusion AV B ee).range : Set (AV).points))) →
          ∃ y : Over.mk (fieldSpecMap k F) ⟶ Z, y ≫ i = (modelPointEquiv AV B ee a).toMul := by
  classical
  letI := stollAuxAlgebra F (PadicComplex 2)
  have polar := sigmaComplementPolar complement
  obtain ⟨emptySection,existsSection⟩ := stollRRSections cc hxC uniformizer irr rr
  obtain ⟨Z,i,cl,red,fin,all⟩ := stoll_strong_algebraic B X g main U h s good 2
    (complexPadic_dense 2) ggk hxC gen uniformizer irr emptySection existsSection
    (fun H i _ hi => polar AV H i hi) rank projective (stollHomFinite (PadicComplex 2) 2 period)
    (sigma_split_actual (PadicComplex 2) 2 sigmaMilneFiniteFlat polar)
  refine ⟨Z,i,cl,red,fin,?_⟩
  intro q _ embedding
  letI := embedding.toAlgebra

  intro basis a ha hc
  let E := (AV).trivialExtension
  obtain ⟨C,hC,hb⟩ := E.basisChart basis
  let D := stollBaseChart B U h s
  let L := (AV).basisLog basis q (PadicComplex q)
  have hl := (AV).basisLog_normalized basis q (PadicComplex q) C hC hb
  obtain ⟨N,hn,_⟩ := main F q (PadicComplex q) (complexPadic_dense q) AV n D good
  have hc' := (AV).trivial_goodParameters C hC
  have hd' := (AV).trivial_goodParameters D good
  have hz : E.ambientCoord D (0 : E.ambientPoints (PadicComplex q)) = 0 := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow F (PadicComplex q))), E.ambientCoord_extend]
    funext j
    rw [VectorExtension.parameterValues, dite_eq_left D.he]
    exact (congrArg (algebraMap F (PadicComplex q)) (hd'.1 j)).trans (map_zero _)
  let T := Matrix.toLin' ((E.coordinateMatrix C hc' D).map (algebraMap F (PadicComplex q)))
  have heq : T.toAddMonoidHom.comp L = N := by
    apply AddMonoidHom.ext
    exact fun x => (E.normalizedLog_change C hc' D q hz L hl N hn x).symm
  apply all q (PadicComplex q) (complexPadic_dense q) (Fin n → PadicComplex q) L
    T.toAddMonoidHom T.continuous_of_finiteDimensional (by rw [heq]; exact hn) a ha
  exact hc.elim (fun hx => E.stoll_log_closure C hc' q L hl _ a hx) id

end Q484.Curve




