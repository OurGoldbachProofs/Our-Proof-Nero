import Q484.Smooth.Ideal
import Q484.Upper.Trace

namespace Q484.TraceComplex
open NumberField Q484.Smooth
open scoped NumberField nonZeroDivisors

variable {F U V : Type} [Field F] [NumberField F]

/-- Section 2, complex branch. Only the denominator ideal is powered.
The dyadic factor is imposed once on the trace multiplier. -/
theorem traceDivisible (q t : ℕ) (T : Matrix U V F) (D : Ideal (𝓞 F))
    (clear : ∀ i j, IdealClears D (T i j)) (ξ : F)
    (hξ : ξ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 : F)^q) *
      ((D ^ t : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F))
    (j : (Fin t → U) × (Fin t → V)) :
    ∃ n : ℤ, algebraMap ℚ ℝ (Algebra.trace ℚ F (ξ * ∏ k, T (j.1 k) (j.2 k))) =
      2^q * (n:ℝ) := by
  change ∃ n : ℤ, (Algebra.trace ℚ F (ξ * ∏ k, T (j.1 k) (j.2 k)) : ℝ) = 2^q * (n:ℝ)
  refine Q484.Upper.firstTraceDivisible
    (fun i : (Fin t → U) × (Fin t → V) => ∏ k, T (i.1 k) (i.2 k))
    q _ ?_ ξ hξ j
  intro η hη i
  obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hη
  obtain ⟨z,hz⟩ := idealClearsFinProduct (fun k => T (i.1 k) (i.2 k))
    (fun k => clear _ _) y hy
  rw [hz]
  exact (IsIntegralClosure.isIntegral ℤ F z).algebraMap

end Q484.TraceComplex

