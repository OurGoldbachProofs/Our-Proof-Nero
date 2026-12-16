import Mathlib

namespace Q484.Curve

theorem sigmaExponentialLift {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    (exp : V →+ G) (surj : Function.Surjective exp) (f : V →+ V)
    (pres : ∀ x ∈ exp.ker, f x ∈ exp.ker) :
    ∃ h : G →+ G, ∀ x, h (exp x) = exp (f x) := by
  classical
  let g := fun y => exp (f (Function.surjInv surj y))
  have comp (x : V) : g (exp x) = exp (f x) := by
    have hx : Function.surjInv surj (exp x) - x ∈ exp.ker := by
      rw [AddMonoidHom.mem_ker,map_sub,Function.surjInv_eq surj,sub_self]
    have := pres _ hx
    rw [AddMonoidHom.mem_ker,map_sub,map_sub,sub_eq_zero] at this
    exact this
  refine ⟨{ toFun := g, map_zero' := ?_, map_add' := ?_ },comp⟩
  · simpa using comp 0
  intro x y
  obtain ⟨u,rfl⟩ := surj x
  obtain ⟨v,rfl⟩ := surj y
  rw [← map_add,comp,comp,comp,map_add,map_add]

end Q484.Curve
