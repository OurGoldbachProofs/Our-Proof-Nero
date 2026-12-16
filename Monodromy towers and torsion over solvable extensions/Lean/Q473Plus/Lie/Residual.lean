import Mathlib

namespace Q473Plus.Lie

variable {A B : Type*} [LieRing A] [LieRing B]

def defect (u : A →+ B) (x y : A) : B := ⁅u x, u y⁆ - u ⁅x, y⁆

private theorem swap (x y : A) : ⁅x, y⁆ = -⁅y, x⁆ := by
  have h := lie_self (x + y)
  rw [add_lie, lie_add, lie_add, lie_self, lie_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem cyclic (x y z : A) :
    ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  rw [leibniz_lie x y z, swap z x, lie_neg, swap z ⁅x, y⁆]
  abel

theorem bianchi (u : A →+ B) (x y z : A) :
    ⁅u x, defect u y z⁆ + ⁅u y, defect u z x⁆ + ⁅u z, defect u x y⁆ -
      (defect u ⁅x, y⁆ z + defect u ⁅y, z⁆ x + defect u ⁅z, x⁆ y) = 0 := by
  have hc := congrArg u (cyclic x y z)
  simp only [map_add, map_zero] at hc
  have hb := cyclic (u x) (u y) (u z)
  unfold defect
  rw [lie_sub, lie_sub, lie_sub, swap (u ⁅x, y⁆) (u z),
    swap (u ⁅y, z⁆) (u x), swap (u ⁅z, x⁆) (u y),
    swap ⁅x, y⁆ z, swap ⁅y, z⁆ x, swap ⁅z, x⁆ y]
  simp only [map_neg]
  calc
    _ = (⁅u x, ⁅u y, u z⁆⁆ + ⁅u y, ⁅u z, u x⁆⁆ + ⁅u z, ⁅u x, u y⁆⁆) -
        (u ⁅x, ⁅y, z⁆⁆ + u ⁅y, ⁅z, x⁆⁆ + u ⁅z, ⁅x, y⁆⁆) := by abel
    _ = 0 := by rw [hb, hc, sub_zero]

theorem quadratic (u v : A →+ B) (x y : A) :
    defect (u - v) x y = defect u x y -
      (⁅u x, v y⁆ + ⁅v x, u y⁆ - v ⁅x, y⁆) + ⁅v x, v y⁆ := by
  simp only [defect, AddMonoidHom.sub_apply, sub_lie, lie_sub]
  abel

end Q473Plus.Lie
