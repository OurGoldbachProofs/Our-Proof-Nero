import Mathlib

namespace Q484.Height
open NumberField

variable {F H : Type*} [Field F] [NumberField F] [Field H]
  (O : Type*) [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
  [Algebra O H] [IsFractionRing O H]

theorem local_integers_map (f : F →+* H) :
    ∃ i : 𝓞 F →+* O, ∀ x : 𝓞 F, algebraMap O H (i x) = f (x : F) := by
  have integral (x : 𝓞 F) : ∃ a : O, algebraMap O H a = f (x : F) := by
    have hx : IsIntegral ℤ (f (x : F)) :=
      IsIntegral.map f.toIntAlgHom (RingOfIntegers.isIntegral_coe x)
    exact IsIntegrallyClosed.isIntegral_iff.mp hx.tower_top
  choose g hg using integral
  have inj := IsFractionRing.injective O H
  refine ⟨{ toFun := g
            map_one' := inj ?_
            map_mul' := fun x y => inj ?_
            map_zero' := inj ?_
            map_add' := fun x y => inj ?_ },hg⟩
  · simp [hg]
  · simp [hg]
  · simp [hg]
  · simp [hg]

end Q484.Height
