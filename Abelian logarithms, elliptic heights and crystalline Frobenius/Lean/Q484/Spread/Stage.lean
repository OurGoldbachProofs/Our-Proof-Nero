import Q484.Spread.ExactCoordinates
import Q484.Spread.LawFactor

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem Model.stage_mon {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
    [GrpObj X] [GrpObj Y] (M : Model X Y) (hm : IsMonHom M.overIso.hom)
    (E : IntermediateField F K) (R : Model (baseChange E X) Y)
    (h : R.proj ≫ (baseChangeModel E X).proj = M.proj) :
    IsMonHom R.overIso.hom := by
  rw [show (baseChangeModel E X).proj =
    pullback.fst _ (fieldSpecMap F E) from Category.id_comp _] at h
  exact M.factor_isMonHom hm E R h

variable [Algebra.IsAlgebraic F K]
  {A : AbelianVariety F} {B : AbelianVariety K}
  {U : VectorExtension A} {V : VectorExtension B}
  (M : Model A.variety B.variety) (P : Model U.total V.total)
  (hm : IsMonHom M.overIso.hom) (hp : IsMonHom P.overIso.hom)
  (hK : V.projection.left ≫ M.proj = P.proj ≫ U.projection.left)
  {ρ : Type} [Fintype ρ]

include hm hp hK in
theorem chart_stage (C : V.parameters ρ) (hg : V.goodParameters C) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (R : Model (baseChangeAbelian E A).variety B.variety)
        (S : Model (baseChangeExtension E U).total V.total)
        (hs : S.respectsAdd),
        IsMonHom R.overIso.hom ∧ IsMonHom S.overIso.hom ∧
        V.projection.left ≫ R.proj = S.proj ≫ (baseChangeExtension E U).projection.left ∧
        ∃ c : (baseChangeExtension E U).parameters ρ,
          (baseChangeExtension E U).goodParameters c ∧ vectorChart S hs c = C := by
  obtain ⟨E, he, R, S, _, hs, hr', hs', hk, c, hc, eq⟩ :=
    exact_coordinates M P (M.respectsAdd_of_isMonHom hm) (P.respectsAdd_of_isMonHom hp) hK C hg
  exact ⟨E, he, R, S, hs, M.stage_mon hm E R hr', P.stage_mon hp E S hs', hk, c, hc, eq⟩

include hm hp hK in
theorem marking_stage [IsAlgClosed K] (C : U.parameters ρ) (hg : U.goodParameters C)
    (x : V.points) (hd : B.cyclicDense (V.project (fieldSource K) x))
    (D : IntermediateField F K) [FiniteDimensional F D] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ D ≤ E ∧
      ∃ (R : Model (baseChangeAbelian E A).variety B.variety)
        (S : Model (baseChangeExtension E U).total V.total) (hs : S.respectsAdd)
        (y : (baseChangeExtension E U).points),
        IsMonHom R.overIso.hom ∧ IsMonHom S.overIso.hom ∧
        V.projection.left ≫ R.proj = S.proj ≫ (baseChangeExtension E U).projection.left ∧
        S.extend hs y = x ∧
        DenseRange (fun n : ℤ => pointSupport (baseChangeAbelian E A).variety
          (n • (baseChangeExtension E U).project (fieldSource E) y).toMul) ∧
        (baseChangeExtension E U).goodParameters (changeChart E C) ∧
        vectorChart S hs (changeChart E C) = vectorChart P (P.respectsAdd_of_isMonHom hp) C := by
  have ha := P.respectsAdd_of_isMonHom hp
  obtain ⟨E, he, hD, h⟩ := finite_dense_marking M P (M.respectsAdd_of_isMonHom hm) ha hK x hd D
  obtain ⟨y, hy, hdy⟩ := h (C := baseChangeAbelian E A) (W := baseChangeExtension E U)
    (baseChangeModel E A.variety) (baseChangeModel E U.total)
    (baseChange_respectsAdd E A.variety) (baseChange_respectsAdd E U.total)
    (baseChange_projection U E)
  obtain ⟨R, hr⟩ := M.factor E (baseChangeModel E A.variety)
  obtain ⟨S, hs⟩ := P.factor E (baseChangeModel E U.total)
  have hs' := factor_respectsAdd P ha E S hs
  refine ⟨E, he, hD, R, S, hs', y, M.stage_mon hm E R hr, P.stage_mon hp E S hs,
    projection_at_stage M P hK E R S hr hs, ?_, hdy, ?_, ?_⟩
  · apply Additive.toMul.injective
    apply S.ext
    rw [← hy]
    exact (S.extend_proj hs' y).trans (P.transfer_proj ha E (baseChangeModel E U.total)
      (baseChange_respectsAdd E U.total) S hs y).symm
  · exact ((baseChangeModel E U.total).vectorGoodParameters_iff
      (E := U) (D := baseChangeExtension E U)
      (origin_proj (U := U) (V := baseChangeExtension E U)
        (baseChangeModel E U.total) (baseChange_respectsAdd E U.total)) C).mpr hg
  · exact (pullChart_factor C (baseChangeModel E U.total).proj S.proj P.proj
      (origin_proj (U := U) (V := baseChangeExtension E U)
        (baseChangeModel E U.total) (baseChange_respectsAdd E U.total))
      (origin_proj (U := baseChangeExtension E U) (V := V) S hs')
      (origin_proj P ha) hs).symm

end Q484.Spread
