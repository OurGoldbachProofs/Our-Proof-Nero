import Q484.JointCrystal.CurveBoxSection

namespace Q484.JointCrystal
open Q484.Height
noncomputable section

variable {I E A : Type} [Fintype I] [AddCommGroup E] [AddCommGroup A]
    (N : ℕ) (s : I → killedBy N A →+ E)

def curveBoxSectionSum : killedBy N (I → A) →+ killedBy N E := by
  let a := coordinateKilledBy N I (AddEquiv.refl (killedBy N A))
  let t : killedBy N (I → A) →+ E :=
    { toFun := fun y => ∑ i, s i (a y i)
      map_zero' := by simp
      map_add' := by
        intro y z
        simp only [map_add, Pi.add_apply, Finset.sum_add_distrib] }
  refine { toFun := fun y => ⟨t y, ?_⟩
           map_zero' := Subtype.ext (map_zero t)
           map_add' := fun x y => Subtype.ext (map_add t x y) }
  have hy : N • y = 0 := Subtype.ext (show N • y.val = 0 from y.property)
  change N • t y = 0
  rw [← map_nsmul, hy, map_zero]

theorem curveBoxSectionSum_val (y : killedBy N (I → A)) :
    (curveBoxSectionSum N s y).val =
      ∑ i, s i (coordinateKilledBy N I (AddEquiv.refl (killedBy N A)) y i) := rfl

theorem curveBoxSectionSum_proj [DecidableEq I] (p : E →+ (I → A))
    (hs : ∀ i (x : killedBy N A), p (s i x) = Pi.single i x.val)
    (y : killedBy N (I → A)) :
    torsionProjection N p (curveBoxSectionSum N s y) = y := by
  apply Subtype.ext
  change p (curveBoxSectionSum N s y).val = y.val
  rw [curveBoxSectionSum_val, map_sum]
  funext j
  simp only [Finset.sum_apply, hs]
  simp [Pi.single_apply, coordinateKilledBy]

end
end Q484.JointCrystal

