import Q484.Spread.ConnectedModelKernel
import Q484.Spread.Group
import Q484.Spread.LawMapModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

namespace Q484.Spread
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (E : IntermediateField F K) (n : ℕ)

theorem kernelTestModel_comp :
    (kernelTestModel E K n).proj ≫ (kernelTestModel F E n).proj =
      (kernelTestModel F K n).proj := by
  have ht : fieldSpecMap E K ≫ fieldSpecMap F E = fieldSpecMap F K := by
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl
  simp only [kernelTestModel_proj, kernelTestProjection, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (AffineSpace.map (Fin n) (fieldSpecMap E K)),
    ← AffineSpace.map_comp, ht]

theorem kernelTestFactor
    (L : Model (baseChange E (kernelTest F n)) (kernelTest K n))
    (hL : L.proj ≫ pullback.fst (kernelTest F n).hom (fieldSpecMap F E) =
      (kernelTestModel F K n).proj) :
    (kernelTestModel E K n).proj ≫ (kernelTestModel F E n).overIso.hom.left = L.proj := by
  change (kernelTestModel E K n).proj ≫ (kernelTestModel F E n).iso.hom = L.proj
  apply pullback.hom_ext
  · rw [Category.assoc, hL]
    exact kernelTestModel_comp E n
  · rw [Category.assoc, (kernelTestModel F E n).structural, (kernelTestModel E K n).comm]
    exact L.comm.symm

end
end Q484.Spread
