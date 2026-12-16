import Q484.Crystal.CMIntegral

namespace Q484.Crystal

open Polynomial

/-- The principal open is used as the actual ring of definition of the
model. A lifted closed point defines a specialization of all coefficients,
including the inverse of the common denominator. -/
theorem evaluate_local_model {k B C : Type*} [Field k] [IsAlgClosed k]
    [CommRing B] [IsDomain B] [Algebra k B] [CommRing C] [Algebra B C]
    (i : Polynomial k →ₐ[k] B) (hi : Function.Injective i)
    (hint : i.toRingHom.IsIntegral) (u : B) (hu : u ≠ 0)
    [IsLocalization.Away u C] :
    ∃ f : Polynomial k, f ≠ 0 ∧ ∀ x : k, f.eval x ≠ 0 →
      ∃ y : C →+* k, y (algebraMap B C (i X)) = x ∧
        ∀ a : k, y (algebraMap B C (algebraMap k B a)) = a := by
  obtain ⟨f,hf,hs⟩ := integral_cover_spread i hi hint u hu
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨y,hy,hn⟩ := hs x hx
  have hunit : IsUnit (y.toRingHom u) := isUnit_iff_ne_zero.mpr hn
  let z : C →+* k := IsLocalization.Away.lift u hunit
  have he (b : B) : z (algebraMap B C b) = y b := by
    exact IsLocalization.Away.lift_eq u hunit b
  refine ⟨z,(he _).trans hy,?_⟩
  intro a
  rw [he,y.commutes]
  rfl

end Q484.Crystal
