import Mathlib

namespace Q473Plus.Effect.Atlas

theorem normal_sections {A B K : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [Field K] [Algebra A B] [Algebra A K] [IsFractionRing A K]
    (j : B →ₐ[A] K) (hj : Function.Injective j) :
    Function.Bijective (algebraMap A (integralClosure A B)) := by
  constructor
  · intro x y h
    apply IsFractionRing.injective A K
    rw [← j.commutes x,← j.commutes y]
    exact congrArg j (congrArg Subtype.val h)
  · intro b
    obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff K).mp
      (inferInstance : IsIntegrallyClosed A) (b.property.map j)
    refine ⟨a,Subtype.ext (hj ?_)⟩
    change j (algebraMap A B a) = j b.val
    rw [j.commutes]
    exact ha

end Q473Plus.Effect.Atlas
