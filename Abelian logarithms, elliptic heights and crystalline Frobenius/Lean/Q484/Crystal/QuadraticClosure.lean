import Q484.Crystal.FrobCofinite

namespace Q484.Crystal
open Filter

variable {G : Type*} [AddCommGroup G] [Infinite G]

omit [Infinite G] in
theorem quadratic_apply (F : AddMonoid.End G) (b c : ℤ) (x : G) :
    (F ^ 2 + (b : AddMonoid.End G) * F + (c : AddMonoid.End G)) x =
      F (F x) + b • F x + c • x := by
  rw [pow_two, ← zsmul_one b, ← zsmul_one c]
  change F (F x) + (b • (1 : AddMonoid.End G)) (F x) + (c • (1 : AddMonoid.End G)) x = _
  rfl

theorem quadratic_closure (F : AddMonoid.End G) (b c : ℤ)
    (h : ∀ᶠ x in cofinite, F (F x) + b • F x + c • x = 0) :
    F ^ 2 + (b : AddMonoid.End G) * F + (c : AddMonoid.End G) = 0 := by
  have bad : {x | ¬ F (F x) + b • F x + c • x = 0}.Finite := h
  apply addHom_eq_off_finite _ _ _ bad
  intro x hx
  exact (quadratic_apply F b c x).trans (not_not.mp hx)

theorem quadratic_closure_apply (F : AddMonoid.End G) (b c : ℤ)
    (h : ∀ᶠ x in cofinite, F (F x) + b • F x + c • x = 0) (x : G) :
    F (F x) + b • F x + c • x = 0 := by
  rw [← quadratic_apply, quadratic_closure F b c h]
  rfl

end Q484.Crystal
