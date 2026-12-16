import Mathlib

namespace Q484.Signed

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (D : Type*) [AddCommGroup D]

/-- Restriction of additive characters along the Selmer restriction map. -/
def selmerDual (i : A →+ B) : (B →+ D) →+ (A →+ D) where
  toFun χ := χ.comp i
  map_zero' := by ext; rfl
  map_add' := by intros; ext; rfl

@[simp] theorem selmerDual_apply (i : A →+ B) (χ : B →+ D) (a : A) :
    selmerDual D i χ a = χ (i a) := rfl

theorem selmerDual_surjective [DivisibleBy D ℤ] (i : A →+ B)
    (hi : Function.Injective i) : Function.Surjective (selmerDual D i) := by
  intro χ
  exact (Module.Baer.of_divisible D).extension_property_addMonoidHom i hi χ

end Q484.Signed
