import Q484.Height.DivisionResidual

namespace Q484.Height

variable {A M T : Type} [AddCommGroup A] [AddCommGroup M] [AddCommGroup T]
  (N : ℕ) (P q : A) (hq : N • q = P)
  (p : T →+ A)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N M))
  (z : killedBy N T →+ killedBy N M)

/-- Write a dual representative as a multiple of the chosen division
point plus a pure torsion point. The torus coordinate enters negatively. -/
def sectionPair : killedBy N T →+ (MarkedDivision N P → killedBy N M) where
  toFun y := Quotient.lift (fun a : DivisionRep N P =>
    e (torsionProjection N p y) (divisionResidual N P q hq a) - a.1 • z y) (by
      intro a b h
      rw [divisionResidual_rel N P q hq a b h]
      obtain ⟨t,ht,_⟩ := h
      have hn : N • z y = 0 := Subtype.ext (z y).property
      rw [ht,add_smul,mul_smul,natCast_zsmul,hn,smul_zero,add_zero])
  map_zero' := by
    funext d
    refine Quotient.inductionOn d ?_
    intro a
    change e (torsionProjection N p 0) (divisionResidual N P q hq a) - a.1 • z 0 = 0
    simp
  map_add' y w := by
    funext d
    refine Quotient.inductionOn d ?_
    intro a
    change e (torsionProjection N p (y+w)) (divisionResidual N P q hq a) - a.1 • z (y+w) =
      (e (torsionProjection N p y) (divisionResidual N P q hq a) - a.1 • z y) +
      (e (torsionProjection N p w) (divisionResidual N P q hq a) - a.1 • z w)
    rw [map_add,map_add,AddMonoidHom.add_apply,map_add,smul_add]
    abel

theorem sectionPair_apply (y : killedBy N T) (a : DivisionRep N P) :
    sectionPair N P q hq p e z y (Quotient.mk _ a) =
      e (torsionProjection N p y) (divisionResidual N P q hq a) - a.1 • z y := rfl

theorem sectionPair_add (y : killedBy N T) (a b : DivisionRep N P) :
    sectionPair N P q hq p e z y (Quotient.mk _ (addDivisionRep N P a b)) =
      sectionPair N P q hq p e z y (Quotient.mk _ a) +
        sectionPair N P q hq p e z y (Quotient.mk _ b) := by
  rw [sectionPair_apply,sectionPair_apply,sectionPair_apply,divisionResidual_add,map_add]
  simp only [addDivisionRep,add_smul]
  abel

theorem sectionPair_pure (y : killedBy N T) (t : killedBy N A) :
    sectionPair N P q hq p e z y (dualPureClass N P t) =
      e (torsionProjection N p y) t := by
  unfold dualPureClass
  rw [sectionPair_apply,divisionResidual_pure]
  simp

theorem sectionPair_lift (y : killedBy N T) :
    sectionPair N P q hq p e z y (dualLiftClass N P q hq) = -z y := by
  unfold dualLiftClass
  rw [sectionPair_apply,divisionResidual_lift]
  simp

end Q484.Height
