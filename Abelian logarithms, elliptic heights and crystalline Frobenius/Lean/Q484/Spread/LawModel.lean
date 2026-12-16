import Q484.Spread.Law
import Q484.Spread.Fpqc

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Spread.Model
open Q484.Geometry

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}

theorem field_pullback_injective (T : Over (Spec (.of F))) :
    Function.Injective ((Over.pullback (fieldSpecMap F K)).map : (T ⟶ X) → _) := by
  intro a b h
  obtain ⟨⟨hs, hf⟩, _⟩ := field_fpqc F K
  have : Epi (pullback.fst T.hom (fieldSpecMap F K)) :=
    Flat.epi_of_flat_of_surjective _
  apply Over.OverMorphism.ext
  apply (cancel_epi (pullback.fst T.hom (fieldSpecMap F K))).mp
  have ha : ((Over.pullback (fieldSpecMap F K)).map a).left ≫
      pullback.fst X.hom (fieldSpecMap F K) =
      pullback.fst T.hom (fieldSpecMap F K) ≫ a.left := pullback.lift_fst _ _ _
  rw [← ha, h]
  exact pullback.lift_fst _ _ _

variable (M : Model X Y) [GrpObj Y] [IsCommMonObj Y]

omit [IsCommMonObj Y] in
theorem respectsAdd_of_mul [GrpObj X] [IsCommMonObj X]
    (t : Y ≅ baseChange K X) (ht : t.hom.left = M.iso.hom)
    (hm : (t.hom ⊗ₘ t.hom) ≫ μ[baseChange K X] = μ[Y] ≫ t.hom) :
    M.respectsAdd := by
  have hd (a : fieldSource K ⟶ Y) :
      M.down a = (baseChangeModel K X).down (a ≫ t.hom) := by
    apply Over.OverMorphism.ext
    change a.left ≫ M.iso.hom ≫ pullback.fst _ _ =
      (a.left ≫ t.hom.left) ≫ 𝟙 _ ≫ pullback.fst _ _
    rw [ht, Category.id_comp, Category.assoc]
  intro a b
  change M.down (a.toMul * b.toMul) = M.down a.toMul * M.down b.toMul
  have hmul : (a.toMul * b.toMul) ≫ t.hom = (a.toMul ≫ t.hom) * (b.toMul ≫ t.hom) := by
    rw [CategoryTheory.Hom.mul_def, Category.assoc, ← hm, lift_map_assoc,
      CategoryTheory.Hom.mul_def]
  rw [hd, hd, hd, hmul]
  exact baseChange_respectsAdd K X (Additive.ofMul (a.toMul ≫ t.hom))
    (Additive.ofMul (b.toMul ≫ t.hom))

theorem group_of_laws (t : Y ≅ baseChange K X) (ht : t.hom.left = M.iso.hom)
    (m : X ⊗ X ⟶ X) (i : X ⟶ X) (e : 𝟙_ (Over (Spec (.of F))) ⟶ X)
    (hm : (t.hom ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ (Over.pullback (fieldSpecMap F K)) X X ≫
      (Over.pullback (fieldSpecMap F K)).map m = μ[Y] ≫ t.hom)
    (hi : t.hom ≫ (Over.pullback (fieldSpecMap F K)).map i = ι[Y] ≫ t.hom)
    (he : Functor.LaxMonoidal.ε (Over.pullback (fieldSpecMap F K)) ≫
      (Over.pullback (fieldSpecMap F K)).map e = η[Y] ≫ t.hom) :
    ∃ _ : GrpObj X, ∃ _ : IsCommMonObj X, M.respectsAdd := by
  obtain ⟨g, c, h, _, _⟩ := descendGroupLaw (Over.pullback (fieldSpecMap F K)) t
    (field_pullback_injective (K := K)) m i e hm hi he
  refine ⟨g, c, M.respectsAdd_of_mul t ht ?_⟩
  rw [← h] at hm
  exact hm

end Q484.Spread.Model
