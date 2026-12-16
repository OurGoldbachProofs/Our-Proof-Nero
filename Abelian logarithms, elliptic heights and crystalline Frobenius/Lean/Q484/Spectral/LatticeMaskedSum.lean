import Q484.Spectral.LatticeNetwork
import Q484.Spectral.LatticeFreeSum

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] LatticePorts.positive

variable {r R N : ℕ} {g : Fin r → ℝ} {J : Type} [Fintype J]
    (D : J → LatticePorts r R g) {L : Type} [Fintype L]

def latticeReducedCoeff (sign : latticeInputs D → latticeWords D → latticeLegs D → L → Bool)
    (output : latticeOutputs D) (input : latticeInputs D)
    (word : latticeWords D) (legs : latticeLegs D) : ℂ :=
  latticeInputProduct D (readFree D legs) input * latticeIndependentChecks D word legs *
    latticeOutputProduct D word output *
    (∏ l, if sign (readFree D legs) word legs l then (-1 : ℂ) else 1)

theorem latticeSignedFreeSum (sign : latticeInputs D → latticeWords D → latticeLegs D → L → Bool)
    (output : latticeOutputs D) (input : latticeInputs D) (F : latticeFillings D → ℂ) :
    ∑ i, (latticeSignedCoeff D sign output input i : ℂ) * F i =
      ∑ word, ∑ legs, latticeReducedCoeff D sign output input word legs *
        F (readFree D legs, word, legs) := by
  simp only [Fintype.sum_prod_type, latticeSignedCoeff_cast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun word _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun legs _ => ?_
  simp only [mul_assoc]
  exact latticeFreeSum D legs (fun i =>
    latticeInputProduct D i input * (latticeIndependentChecks D word legs *
      (latticeOutputProduct D word output *
        ((∏ l, if sign i word legs l then (-1 : ℂ) else 1) * F (i, word, legs)))))
    |>.trans (by simp only [latticeReducedCoeff, mul_assoc])

variable {Ω : Type} (draw : Ω → PortShuffle D)
    (sgnBits : Ω → latticeInputs D → latticeWords D → latticeLegs D → L → Bool)
    (E Z G : Ω → latticeFillings D → Fin (R*N) → ℝ)

set_option maxHeartbeats 800000 in
theorem latticeMaskedSum (e : Finset (Fin (R*N))) (w : Ω)
    (output : latticeOutputs D) (input : latticeInputs D) :
    latticeMatrix D draw sgnBits E Z G e w output input =
      ∑ word, ∑ legs, latticeReducedCoeff (shuffledPorts D (draw w)) (sgnBits w)
        output input word legs *
        ((∏ j ∈ e, (E w (readFree D legs, word, legs) j : ℂ)) *
          ∏ j ∈ eᶜ, ((Z w (readFree D legs, word, legs) j : ℂ) +
            (G w (readFree D legs, word, legs) j : ℂ))) := by
  unfold latticeMatrix maskedEntry
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_prod, Complex.ofReal_add]
  exact latticeSignedFreeSum (shuffledPorts D (draw w)) (sgnBits w) output input
    (fun i => (∏ j ∈ e, (E w i j : ℂ)) *
      ∏ j ∈ eᶜ, ((Z w i j : ℂ) + (G w i j : ℂ)))

end
end Q484.Spectral
