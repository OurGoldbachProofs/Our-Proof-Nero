import Q484.Local.LetterTrace
import Q484.Criterion.LocalCongruence

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Criterion

variable {F L : Type} [Field F] [NumberField F] [NormedField L] [IsAlgClosed L]
    [IsUltrametricDist L] [CharZero L] (p : ℕ) [hp : Fact p.Prime]
    (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)

include hn in
/-- All primes above the rational prime are required, including those
outside any chosen set of receiving places of an intermediate field. -/
theorem absoluteLetterTrace (x : F) (B : ℝ)
    (hx : ∀ w : Ideal (𝓞 ℚ), ∀ [w.IsMaximal] [w.LiesOver (Ideal.span {(p : ℤ)})],
      ∀ v : ↥(primesOverFinset w (𝓞 F)), ‖algebraMap F (receiveField F p w v) x‖ ≤ B) :
    ‖algebraMap ℚ L (Algebra.trace ℚ F x)‖ ≤ B := by
  let w := markedPlace (algebraMap ℚ L)
  letI : w.IsMaximal := markedPlace_isMaximal _ hp.out hn
  letI : w.LiesOver (Ideal.span {(p : ℤ)}) := markedPlace_liesOver _ hp.out hn
  exact letterTrace p hn w rfl x (hx w)

include hn in
theorem rawTraceArray_weighted {J D U : Type}
    (s : Finset (Ideal (𝓞 F))) (samples : Ideal (𝓞 F) → Finset D)
    (ξ : F) (A : J → F) (lift : Ideal (𝓞 F) → D → F)
    (T : Ideal (𝓞 F) → D → J → F) (j : J)
    (u : Finset U) (weight : U → F) (B : ℝ)
    (hx : ∀ w : Ideal (𝓞 ℚ), ∀ [w.IsMaximal] [w.LiesOver (Ideal.span {(p : ℤ)})],
      ∀ v : ↥(primesOverFinset w (𝓞 F)),
      (∏ i ∈ u, ‖algebraMap F (receiveField F p w v) (weight i)‖) *
        ‖algebraMap F (receiveField F p w v) (rawTraceArray s samples ξ A lift T j)‖ ≤ B) :
    ‖algebraMap ℚ L (Algebra.trace ℚ F
      ((∏ i ∈ u, weight i) * rawTraceArray s samples ξ A lift T j))‖ ≤ B := by
  apply absoluteLetterTrace p hn _ B
  intro w _ _ v
  rw [map_mul, norm_mul, map_prod, norm_prod]
  exact hx w v

end Q484.Local
