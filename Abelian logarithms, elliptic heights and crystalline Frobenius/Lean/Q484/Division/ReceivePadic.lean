import Q484.Division.Receive
import Q484.Division.PadicAlgebra

namespace Q484.Division
open NumberField IsDedekindDomain

variable {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F)))

noncomputable instance receive_padic :
    NormedAlgebra ℚ_[p] (receiveField F p place v) :=
  padicNormedAlgebra p _ (receive_norm_cast F p place v)

end Q484.Division
