import Q484.Curve.Quintic

namespace Q484.Curve
open Polynomial NumberField
noncomputable section

abbrev QuinticRoots := (descentQuintic ℚ).rootSet (descentQuintic ℚ).SplittingField

private theorem eval_quintic_aux {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (a : A) : aeval a (descentQuintic R) = a ^ 5 - a ^ 3 - 1 := by
  simp [descentQuintic]

theorem quinticRootRelation (x : QuinticRoots) : x.val ^ 5 = x.val ^ 3 + 1 := by
  have h := (mem_rootSet.mp x.property).2
  rw [eval_quintic_aux] at h
  linear_combination h

def integralQuinticRoot (x : QuinticRoots) : 𝓞 (descentQuintic ℚ).SplittingField :=
  ⟨x.val, descentQuintic ℤ, descentQuinticMonic ℤ, by
    change aeval x.val (descentQuintic ℤ) = 0
    rw [eval_quintic_aux]
    linear_combination quinticRootRelation x⟩

theorem integralQuinticRelation (x : QuinticRoots) :
    integralQuinticRoot x ^ 5 = integralQuinticRoot x ^ 3 + 1 := by
  apply Subtype.ext
  exact quinticRootRelation x

private theorem separate_five {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [CharP F 3] (f : R →+* F) (a b : R)
    (ha : a ^ 5 = a ^ 3 + 1) (hb : b ^ 5 = b ^ 3 + 1)
    (h : f a = f b) : a = b := by
  by_contra ne
  have d : a^4 + a^3*b + a^2*b^2 + a*b^3 + b^4 - (a^2 + a*b + b^2) = 0 := by
    apply (mul_eq_zero.mp (show (a-b) *
      (a^4 + a^3*b + a^2*b^2 + a*b^3 + b^4 - (a^2 + a*b + b^2)) = 0 by
        linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr ne)
  have e := congrArg f d
  simp only [map_zero, map_sub, map_add, map_mul, map_pow, h] at e
  have three : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have zero : f b ^ 4 = 0 := by
    linear_combination -e + (2 * f b ^ 4 - f b ^ 2) * three
  have hz : f b = 0 := eq_zero_of_pow_eq_zero zero
  have rel := congrArg f hb
  simp [hz] at rel

theorem quinticDistinctThree (Q : Ideal (𝓞 (descentQuintic ℚ).SplittingField))
    [Q.IsMaximal] [CharP ((𝓞 (descentQuintic ℚ).SplittingField) ⧸ Q) 3] :
    Function.Injective (fun x : QuinticRoots => Ideal.Quotient.mk Q (integralQuinticRoot x)) := by
  let _ := Ideal.Quotient.field Q
  intro x y h
  have e := separate_five (Ideal.Quotient.mk Q) _ _
    (integralQuinticRelation x) (integralQuinticRelation y) h
  have he := congrArg Subtype.val e
  exact Subtype.ext he

end
end Q484.Curve
