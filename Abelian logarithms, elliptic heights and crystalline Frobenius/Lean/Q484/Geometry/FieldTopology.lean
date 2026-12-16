import Q484.Geometry.SectionExtension

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

namespace Q484.Geometry
noncomputable section
universe u
variable (K L M : Type u) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- Morphism of the two parameter schemes over the fixed ground field. -/
def fieldTowerArrow : Over.mk (fieldSpecMap K M) ⟶ Over.mk (fieldSpecMap K L) :=
  Over.homMk (fieldSpecMap L M) (by
    change Spec.map (CommRingCat.ofHom (algebraMap L M)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K M))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext k
    exact (IsScalarTower.algebraMap_apply K L M k).symm)

theorem fieldTowerArrow_comp :
    fieldTowerArrow K L M ≫ fieldPointArrow K L = fieldPointArrow K M := by
  apply Over.OverMorphism.ext
  exact Over.w (fieldTowerArrow K L M)

variable {K L M} [TopologicalSpace L] [TopologicalSpace M]
attribute [local instance] fieldPointTopology

theorem fieldTower_continuous (A : Over (Spec (.of K))) (h : Continuous (algebraMap L M)) :
    Continuous (fun x : Over.mk (fieldSpecMap K L) ⟶ A => fieldTowerArrow K L M ≫ x) := by
  apply continuous_generateFrom_iff.mpr
  rintro W ⟨U, s, V, hV, rfl⟩
  have hopen := fieldPoint_isOpen (A := A) (L := L) U s
    (algebraMap L M ⁻¹' V) (hV.preimage h)
  convert hopen using 1
  ext x
  have hmem : (fieldTowerArrow K L M ≫ x).left (⊥ : PrimeSpectrum M) ∈ U ↔
      x.left (⊥ : PrimeSpectrum L) ∈ U := by
    change x.left (fieldSpecMap L M (⊥ : PrimeSpectrum M)) ∈ U ↔ _
    rw [Subsingleton.elim (fieldSpecMap L M (⊥ : PrimeSpectrum M)) (⊥ : PrimeSpectrum L)]
  constructor
  · rintro ⟨hx, hv⟩
    have he := sectionValue_fieldSpecMap (K := L) (L := M) U s x.left hx (hmem.mp hx)
    refine ⟨hmem.mp hx, ?_⟩
    change algebraMap L M (sectionValue U s x.left (hmem.mp hx)) ∈ V
    rw [← he]
    exact hv
  · rintro ⟨hx, hv⟩
    refine ⟨hmem.mpr hx, ?_⟩
    change sectionValue U s (fieldSpecMap L M ≫ x.left) (hmem.mpr hx) ∈ V
    exact (congrArg (fun t : M => t ∈ V)
      (sectionValue_fieldSpecMap (K := L) (L := M) U s x.left (hmem.mpr hx) hx)).mpr hv

theorem restrictPoints_fieldTower_continuous (A : Over (Spec (.of K))) [GrpObj A]
    (h : Continuous (algebraMap L M)) :
    @Continuous (schemePoints A (Over.mk (fieldSpecMap K L)))
      (schemePoints A (Over.mk (fieldSpecMap K M)))
      (fieldPointTopology L A) (fieldPointTopology M A)
      (restrictPoints A (fieldTowerArrow K L M)) :=
  fieldTower_continuous A h

end
end Q484.Geometry
