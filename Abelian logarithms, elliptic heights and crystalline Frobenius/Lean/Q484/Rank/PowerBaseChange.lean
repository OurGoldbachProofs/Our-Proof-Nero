import Q484.Rank.BaseSupport
import Q484.Geometry.Translations

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section

variable (P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
  (B : AbelianVariety K)
  (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
  (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)

include he

def powerBasePoint (x : B.points) : P.pointsOver K :=
  Additive.ofMul (Over.homMk ((x.toMul.left ≫ e.hom) ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      Category.assoc x.toMul.left e.hom, he, Over.w]
    exact Category.id_comp _))

theorem powerBasePoint_lift (x : B.points) :
    baseLift P K (powerBasePoint P K B e he x) = x.toMul.left ≫ e.hom := by
  apply pullback.hom_ext
  · rw [baseLift_fst]
    rfl
  · rw [baseLift_snd, Category.assoc, he, Over.w]
    rfl

def powerBaseInv (x : P.pointsOver K) : B.points :=
  Additive.ofMul (Over.homMk (baseLift P K x ≫ e.inv) (by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc, baseLift_snd]
    rfl))

def powerBaseEquiv : B.points ≃ P.pointsOver K where
  toFun := powerBasePoint P K B e he
  invFun := powerBaseInv P K B e he
  left_inv x := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change baseLift P K (powerBasePoint P K B e he x) ≫ e.inv = x.toMul.left
    rw [powerBasePoint_lift, Category.assoc, e.hom_inv_id, Category.comp_id]
  right_inv x := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change ((baseLift P K x ≫ e.inv) ≫ e.hom) ≫ pullback.fst _ _ = x.toMul.left
    rw [Category.assoc (baseLift P K x), e.inv_hom_id, Category.comp_id, baseLift_fst]

def powerBaseHomeomorph :
    letI := schemePointZariski B.variety
    letI := baseTopology P K
    B.points ≃ₜ P.pointsOver K := by
  letI := schemePointZariski B.variety
  letI := baseTopology P K
  let support : B.points → B.variety.left := fun x => pointSupport B.variety x.toMul
  have hB : Topology.IsInducing support := ⟨rfl⟩
  have hP : Topology.IsInducing (baseSupport P K) := ⟨rfl⟩
  refine ⟨powerBaseEquiv P K B e he, hP.continuous_iff.mpr ?_, hB.continuous_iff.mpr ?_⟩
  · have h : baseSupport P K ∘ (powerBaseEquiv P K B e he).toFun = e.hom ∘ support := by
      funext x
      change baseLift P K (powerBasePoint P K B e he x) (⊥ : PrimeSpectrum K) = _
      rw [powerBasePoint_lift]
      rfl
    rw [h]
    exact e.hom.continuous.comp hB.continuous
  · exact e.inv.continuous.comp hP.continuous

end
end Q484.Rank
