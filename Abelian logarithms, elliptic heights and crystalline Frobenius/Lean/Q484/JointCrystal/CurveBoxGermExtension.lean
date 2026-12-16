import Mathlib

namespace Q484.JointCrystal

private structure GermExtensionPoint {A B : Type} (d : A → A → B) where
  base : A
  fibre : B

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (d : A → A → B) (norm : ∀ x, d 0 x = 0) (sym : ∀ x y, d x y = d y x)
    (coc : ∀ x y z, d x y + d (x+y) z = d y z + d x (y+z))

private instance : Zero (GermExtensionPoint d) := ⟨⟨0,0⟩⟩
private instance : Add (GermExtensionPoint d) :=
  ⟨fun x y => ⟨x.base+y.base,x.fibre+y.fibre-d x.base y.base⟩⟩
private instance : Neg (GermExtensionPoint d) :=
  ⟨fun x => ⟨-x.base,d (-x.base) x.base-x.fibre⟩⟩

private abbrev germExtensionGroup (norm : ∀ x, d 0 x = 0) (sym : ∀ x y, d x y = d y x) (coc : ∀ x y z, d x y + d (x+y) z = d y z + d x (y+z)) : AddCommGroup (GermExtensionPoint d) where
  nsmul := nsmulRec
  zsmul := zsmulRec nsmulRec
  zero_add := by
    rintro ⟨x,t⟩
    change GermExtensionPoint.mk (d := d) (0+x) (0+t-d 0 x) = _
    rw [norm,zero_add,zero_add,sub_zero]
  add_zero := by
    rintro ⟨x,t⟩
    change GermExtensionPoint.mk (d := d) (x+0) (t+0-d x 0) = _
    rw [sym x 0,norm,add_zero,add_zero,sub_zero]
  neg_add_cancel := by
    rintro ⟨x,t⟩
    change GermExtensionPoint.mk (d := d) (-x+x) (d (-x) x-t+t-d (-x) x) = _
    rw [neg_add_cancel,sub_add_cancel,sub_self] <;> rfl
  add_comm := by
    rintro ⟨x,t⟩ ⟨y,u⟩
    change GermExtensionPoint.mk (d := d) (x+y) (t+u-d x y) =
      GermExtensionPoint.mk (d := d) (y+x) (u+t-d y x)
    rw [add_comm x y,add_comm t u,sym x y]
  add_assoc := by
    rintro ⟨x,t⟩ ⟨y,u⟩ ⟨z,v⟩
    change GermExtensionPoint.mk (d := d) (x+y+z) (t+u-d x y+v-d (x+y) z) =
      GermExtensionPoint.mk (d := d) (x+(y+z)) (t+(u+v-d y z)-d x (y+z))
    rw [add_assoc x y z]
    congr 1
    calc
      _ = t+u+v-(d x y+d (x+y) z) := by abel
      _ = _ := by rw [coc]; abel

include norm sym coc in
theorem curveBoxGermExtension :
    ∃ (G : Type) (_ : AddCommGroup G) (π : G →+ A) (κ : B →+ G) (b : G → B),
      Function.Injective κ ∧ Function.Surjective π ∧ (∀ x, π x = 0 ↔ ∃ t, κ t = x) ∧
      (∀ x t, b (x+κ t) = b x+t) ∧ (∀ x y, b (x+y) = b x+b y-d (π x) (π y)) ∧
      Function.Bijective (fun x => (π x,b x)) := by
  letI : AddCommGroup (GermExtensionPoint d) := germExtensionGroup d norm sym coc
  let π : GermExtensionPoint d →+ A := {
    toFun := GermExtensionPoint.base
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let κ : B →+ GermExtensionPoint d := {
    toFun := fun t => ⟨0,t⟩
    map_zero' := rfl
    map_add' := by
      intro t u
      change GermExtensionPoint.mk (d := d) 0 (t+u) =
        GermExtensionPoint.mk (d := d) (0+0) (t+u-d 0 0)
      rw [norm,zero_add,sub_zero] }
  refine ⟨GermExtensionPoint d,inferInstance,π,κ,GermExtensionPoint.fibre,
    fun _ _ e => congrArg GermExtensionPoint.fibre e,fun x => ⟨⟨x,0⟩,rfl⟩,?_,?_,
    fun _ _ => rfl,?_,?_⟩
  · rintro ⟨x,t⟩
    change x = 0 ↔ ∃ u, GermExtensionPoint.mk (d := d) 0 u = ⟨x,t⟩
    constructor
    · rintro rfl
      exact ⟨t,rfl⟩
    · rintro ⟨u,e⟩
      exact (congrArg GermExtensionPoint.base e).symm
  · rintro ⟨x,t⟩ u
    change t+u-d x 0 = t+u
    rw [sym x 0,norm,sub_zero]
  · rintro ⟨x,t⟩ ⟨y,u⟩ e
    change (x,t) = (y,u) at e
    cases e
    rfl
  · rintro ⟨x,t⟩
    exact ⟨⟨x,t⟩,rfl⟩

end Q484.JointCrystal


