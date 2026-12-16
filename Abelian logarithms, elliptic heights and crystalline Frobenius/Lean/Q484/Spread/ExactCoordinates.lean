import Q484.Spread.FactorAdd
import Q484.Spread.ModelLog
import Q484.Spread.ChartModel
import Q484.Spread.SectionsModel

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  {A : AbelianVariety F} {B : AbelianVariety K}
  {U : VectorExtension A} {V : VectorExtension B}
  (M : Model A.variety B.variety) (P : Model U.total V.total)
  (hm : M.respectsAdd) (hp : P.respectsAdd)
  (hK : V.projection.left ≫ M.proj = P.proj ≫ U.projection.left)
  {ρ : Type} [Fintype ρ]

include hK in
theorem projection_at_stage (E : IntermediateField F K)
    (R : Model (baseChange E A.variety) B.variety)
    (S : Model (baseChange E U.total) V.total)
    (hr : R.proj ≫ (baseChangeModel E A.variety).proj = M.proj)
    (hs : S.proj ≫ (baseChangeModel E U.total).proj = P.proj) :
    V.projection.left ≫ R.proj = S.proj ≫ (baseChangeExtension E U).projection.left := by
  apply (baseChangeModel E A.variety).cartesian.hom_ext
  · rw [Category.assoc, hr, hK, Category.assoc S.proj]
    exact (congrArg (fun f => f ≫ U.projection.left) hs.symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun f => S.proj ≫ f) (baseChange_projection U E).symm))
  · rw [Category.assoc, R.comm, ← Category.assoc, Over.w, Category.assoc,
      Over.w]
    exact S.comm.symm

include hm hp hK in
theorem exact_coordinates (C : V.parameters ρ) (hg : V.goodParameters C) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (R : Model (baseChangeAbelian E A).variety B.variety)
        (S : Model (baseChangeExtension E U).total V.total)
        (_ : R.respectsAdd) (hs : S.respectsAdd),
        R.proj ≫ (baseChangeModel E A.variety).proj = M.proj ∧
        S.proj ≫ (baseChangeModel E U.total).proj = P.proj ∧
        V.projection.left ≫ R.proj = S.proj ≫ (baseChangeExtension E U).projection.left ∧
        ∃ c : (baseChangeExtension E U).parameters ρ,
          (baseChangeExtension E U).goodParameters c ∧ vectorChart S hs c = C := by
  have : IsLocallyNoetherian U.total.left := LocallyOfFiniteType.isLocallyNoetherian U.total.hom
  have : IsLocallyNoetherian V.total.left := LocallyOfFiniteType.isLocallyNoetherian V.total.hom
  have : CompactSpace V.total.left := QuasiCompact.compactSpace_of_compactSpace V.total.hom
  have : AlgebraicGeometry.IsNoetherian V.total.left := ⟨⟩
  have : TopologicalSpace.NoetherianSpace V.total.left := by infer_instance
  obtain ⟨E, he, S, hs, c, hc, eq⟩ := P.exactChart U.origin V.origin (origin_proj P hp) C
  obtain ⟨R, hr⟩ := M.factor E (baseChangeModel E A.variety)
  have hs' := factor_respectsAdd P hp E S hs
  refine ⟨E, he, R, S, factor_respectsAdd M hm E R hr, hs', hr, hs,
    projection_at_stage M P hK E R S hr hs, ?_⟩
  have hz : (baseChangeModel E U.total).up (fieldPointArrow F E ≫ U.origin) =
      (baseChangeExtension E U).origin :=
    congrArg Additive.toMul
      (map_zero ((baseChangeModel E U.total).extend (baseChange_respectsAdd E U.total)))
  generalize (baseChangeModel E U.total).up (fieldPointArrow F E ≫ U.origin) = z at c hc eq hz
  subst z

  refine ⟨c, ?_, eq⟩
  apply (S.vectorGoodParameters_iff (E := baseChangeExtension E U) (D := V) hc c).mp
  exact Eq.mpr (congrArg V.goodParameters eq) hg

end Q484.Spread

