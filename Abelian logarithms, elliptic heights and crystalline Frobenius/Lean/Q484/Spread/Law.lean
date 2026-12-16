import Q484.Spread.Group

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Spread

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category C] [Category D]
  [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

/-- Check the operations on generalized points after applying a faithful functor. -/
theorem descendGroupLaw (B : C ⥤ D) [B.Monoidal]
    {X : C} {Y : D} [GrpObj Y] [IsCommMonObj Y] (t : Y ≅ B.obj X)
    (inj : ∀ T : C, Function.Injective (B.map : (T ⟶ X) → _))
    (m : X ⊗ X ⟶ X) (i : X ⟶ X) (e : 𝟙_ C ⟶ X)
    (hm : (t.hom ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ B X X ≫ B.map m = μ[Y] ≫ t.hom)
    (hi : t.hom ≫ B.map i = ι[Y] ≫ t.hom)
    (he : Functor.LaxMonoidal.ε B ≫ B.map e = η[Y] ≫ t.hom) :
    ∃ _ : GrpObj X, IsCommMonObj X ∧ μ[X] = m ∧ ι[X] = i ∧ η[X] = e := by
  let j {T : C} (a : T ⟶ X) := B.map a ≫ t.inv
  have hj {T : C} : Function.Injective (j (T := T)) :=
    fun _ _ h => inj T ((cancel_mono t.inv).mp h)
  have jm {T : C} (a b : T ⟶ X) : j (lift a b ≫ m) = j a * j b := by
    apply (cancel_mono t.hom).mp
    rw [CategoryTheory.Hom.mul_def, Category.assoc, Category.assoc, ← hm, lift_map_assoc]
    simp only [j, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp,
      Functor.Monoidal.lift_μ_assoc]
  have je (T : C) : j (toUnit T ≫ e) = 1 := by
    apply (cancel_mono t.hom).mp
    rw [CategoryTheory.Hom.one_def, Category.assoc, Category.assoc, ← he]
    simp only [Iso.inv_hom_id, Category.comp_id, Functor.map_comp, Functor.Monoidal.toUnit_ε_assoc]
  have ji : j i = (j (𝟙 X))⁻¹ := by
    change j i = j (𝟙 X) ≫ ι[Y]
    apply (cancel_mono t.hom).mp
    rw [Category.assoc, Category.assoc, ← hi]
    simp [j]
  have jp {T : C} (a : T ⟶ X ⊗ X) :
      j (a ≫ m) = j (a ≫ fst _ _) * j (a ≫ snd _ _) := by
    rw [← jm, lift_comp_fst_snd]
  let g : GrpObj X := {
    one := e
    mul := m
    inv := i
    one_mul := by
      apply hj
      rw [jp, whiskerRight_fst, whiskerRight_snd, leftUnitor_hom,
        toUnit_unique (fst (𝟙_ C) X) (toUnit _), je, one_mul]
    mul_one := by
      apply hj
      rw [jp, whiskerLeft_fst, whiskerLeft_snd, rightUnitor_hom,
        toUnit_unique (snd X (𝟙_ C)) (toUnit _), je, mul_one]
    mul_assoc := by
      apply hj
      rw [← Category.assoc, jp, whiskerRight_fst, whiskerRight_snd, jp, jp,
        Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd,
        associator_hom_fst, ← Category.assoc, jp, Category.assoc, Category.assoc,
        associator_hom_snd_fst, associator_hom_snd_snd, mul_assoc]
    left_inv := by
      apply hj
      rw [jm, ji, je, inv_mul_cancel]
    right_inv := by
      apply hj
      rw [jm, ji, je, mul_inv_cancel] }
  refine ⟨g, ⟨?_⟩, rfl, rfl, rfl⟩
  change (β_ X X).hom ≫ m = m
  apply hj
  rw [← lift_snd_fst, jm, mul_comm, ← jm, lift_fst_snd, Category.id_comp]

end Q484.Spread
