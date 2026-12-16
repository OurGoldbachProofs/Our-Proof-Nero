import Q484.JointCrystal.CurveIntegralFrame
import Mathlib.Tactic.Abel

namespace Q484.JointCrystal

variable {Y B A T : Type} [AddCommGroup Y] [AddCommGroup B] [AddCommGroup A] [AddCommGroup T]

theorem curve_integral_chart_group
    (p : Y →+ B) (tower : A →+ B) (inj : Function.Injective tower)
    (torus : T →+ Y) (vertical : ∀ t, p (torus t) = 0)
    (lift : A → Y) (base : ∀ a, p (lift a) = tower a)
    (law : ∀ a b, ∃ t, lift a + lift b = lift (a+b) + torus t) :
    ∃ D : AddSubgroup Y, (∀ a, lift a ∈ D) ∧ (∀ t, torus t ∈ D) ∧
      ∀ y ∈ D, p y = 0 → ∃ t, torus t = y := by
  obtain ⟨u,hu⟩ := law 0 0
  rw [zero_add] at hu
  have origin : lift 0 = torus u := add_left_cancel hu
  let D : AddSubgroup Y := {
    carrier := { y | ∃ a t, y = lift a + torus t }
    zero_mem' := ⟨0,-u,by rw [origin,map_neg,add_neg_cancel]⟩
    add_mem' := by
      rintro _ _ ⟨a,t,rfl⟩ ⟨b,s,rfl⟩
      obtain ⟨v,hv⟩ := law a b
      refine ⟨a+b,v+(t+s),?_⟩
      rw [add_add_add_comm,hv,map_add,map_add,add_assoc]
    neg_mem' := by
      rintro _ ⟨a,t,rfl⟩
      obtain ⟨v,hv⟩ := law a (-a)
      rw [add_neg_cancel,origin] at hv
      refine ⟨-a,-(u+v+t),?_⟩
      rw [map_neg,map_add,map_add,← hv]
      abel }
  refine ⟨D,fun a => ⟨a,0,by rw [map_zero,add_zero]⟩,?_,?_⟩
  · intro t
    exact ⟨0,t-u,by rw [origin,map_sub]; abel⟩
  · rintro _ ⟨a,t,rfl⟩ h
    rw [map_add,vertical,add_zero,base] at h
    have ha : a = 0 := inj (h.trans tower.map_zero.symm)
    exact ⟨u+t,by rw [ha,origin,map_add]⟩

end Q484.JointCrystal
