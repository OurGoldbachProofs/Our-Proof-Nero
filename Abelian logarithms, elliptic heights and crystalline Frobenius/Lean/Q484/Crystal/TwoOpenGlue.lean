import Mathlib

namespace Q484.Crystal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Two maps on an open cover glue uniquely when their restrictions agree. -/
theorem twoOpenGlue {X Y : Scheme} (U V : X.Opens) (cover : U ⊔ V = ⊤)
    (f : U.toScheme ⟶ Y) (g : V.toScheme ⟶ Y)
    (agree : X.homOfLE (inf_le_left (a := U) (b := V)) ≫ f =
      X.homOfLE (inf_le_right (a := U) (b := V)) ≫ g) :
    ∃! F : X ⟶ Y, U.ι ≫ F = f ∧ V.ι ≫ F = g := by
  have compat {T : Scheme} (a : T ⟶ U.toScheme) (b : T ⟶ V.toScheme)
      (w : a ≫ U.ι = b ≫ V.ι) : a ≫ f = b ≫ g := by
    have sq := isPullback_opens_inf U V
    have eq := congrArg (fun m => sq.lift a b w ≫ m) agree
    simpa only [← Category.assoc, sq.lift_fst, sq.lift_snd] using eq
  let W : Bool → X.Opens := fun i => if i then V else U
  have hw : iSup W = ⊤ := by simpa [W, iSup_bool_eq, sup_comm] using cover
  let D := X.openCoverOfIsOpenCover W hw
  let m : ∀ i : Bool, (W i).toScheme ⟶ Y
    | false => f
    | true => g
  have ok : ∀ i j : Bool, pullback.fst (W i).ι (W j).ι ≫ m i =
      pullback.snd (W i).ι (W j).ι ≫ m j := by
    intro i j
    cases i <;> cases j
    · rw [(cancel_mono (W false).ι).mp (pullback.condition (f := (W false).ι)
        (g := (W false).ι))]
    · exact compat _ _ pullback.condition
    · exact (compat _ _ pullback.condition.symm).symm
    · rw [(cancel_mono (W true).ι).mp (pullback.condition (f := (W true).ι)
        (g := (W true).ι))]
  refine ⟨D.glueMorphisms m ok, ⟨D.ι_glueMorphisms m ok false,
    D.ι_glueMorphisms m ok true⟩, ?_⟩
  intro F hF
  apply D.hom_ext
  intro i
  rw [D.ι_glueMorphisms]
  change Bool at i
  cases i
  · exact hF.1
  · exact hF.2

end Q484.Crystal
