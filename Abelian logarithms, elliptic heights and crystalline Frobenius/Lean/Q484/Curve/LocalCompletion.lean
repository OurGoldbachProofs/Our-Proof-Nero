import Q484.Curve.EvenSquare
import Q484.Curve.OddRestriction

namespace Q484.Curve
open IsDedekindDomain
noncomputable section

def descentTwoPlace : HeightOneSpectrum DescentIntegers :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime descentPrimeTwo.ne_zero).mpr descentPrimeTwo,
   by rw [Ne, Ideal.span_singleton_eq_bot]; exact descentPrimeTwo.ne_zero⟩

abbrev DescentCompletion := descentTwoPlace.adicCompletion DescentField
abbrev DescentLocalIntegers := ↥(descentTwoPlace.adicCompletionIntegers DescentField)



instance descentCompletionChar : CharZero DescentCompletion where
  cast_injective := by
    intro a b h
    apply Nat.cast_injective (R := DescentField)
    apply (algebraMap DescentField DescentCompletion).injective
    simpa only [map_natCast] using h

end
end Q484.Curve
