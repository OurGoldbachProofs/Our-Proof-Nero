import Q484.Division.Descent
import Q484.Division.Marked
import Q484.Readout.SchemeGrid

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

namespace Q484.Division

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  (E : Over (Spec (.of K))) [GrpObj E]

/-- A point defined over an intermediate field is fixed by its pointwise stabilizer. -/
theorem fixingSubgroup_smul_tower (L : IntermediateField K Ω)
    (σ : Ω ≃ₐ[K] Ω) (hσ : σ ∈ L.fixingSubgroup) (x : fieldRows E L) :
    σ • towerPoints K L Ω E x = towerPoints K L Ω E x := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have h : galoisArrow σ ≫ towerArrow K L Ω = towerArrow K L Ω := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact hσ z z.property
  change Additive.ofMul (galoisArrow σ ≫ towerArrow K L Ω ≫ x.toMul) =
    Additive.ofMul (towerArrow K L Ω ≫ x.toMul)
  rw [← Category.assoc, h]

/-- The fixed field of the pointwise stabilizer is the least field of
definition of the full division fiber. No normality of the competing
intermediate field is required. -/
theorem markedField_isLeast [IsGalois K Ω] [IsCommMonObj E]
    (N : ℕ) (Q : fieldRows E Ω) :
    IsLeast {L : IntermediateField K Ω | ∀ y : fieldRows E Ω, N • y = N • Q →
      ∃ x, towerPoints K L Ω E x = y}
      (IntermediateField.fixedField (markedStabilizer K Ω N Q)) := by
  constructor
  · intro y hy
    exact descendFixed E _ y fun σ hσ => (mem_markedStabilizer.mp hσ) y hy
  intro L hL z hz
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  apply (IntermediateField.mem_fixedField_iff (markedStabilizer K Ω N Q) z).mp hz σ
  apply mem_markedStabilizer.mpr
  intro y hy
  obtain ⟨x, rfl⟩ := hL y hy
  exact fixingSubgroup_smul_tower E L σ hσ x

end Q484.Division
