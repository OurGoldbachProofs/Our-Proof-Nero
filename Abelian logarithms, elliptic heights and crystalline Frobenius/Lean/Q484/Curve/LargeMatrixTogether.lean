import Q484.Curve.LargeMatrixGround
import Q484.Curve.LargeMatrixCommon

namespace Q484.Curve
open Module

theorem largeMatrixTogether
    {D E M I : Type*} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Ring E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M]
    [Nonempty I] {g n : ℕ} [NeZero n] {a : I → ℕ}
    (inc : D →ₐ[ℚ] E) (r : I → E →ₐ[ℚ] Matrix (Fin n) (Fin n) ℂ)
    (π : ∀ i, M →ₗ[ℚ] Matrix (Fin n) (Fin (a i)) ℂ)
    (act : ∀ i u x, π i (u • x) = r i u * π i x)
    (hm : finrank ℚ M = 2*g)
    (hmax : ∀ i, g*n < a i * finrank ℚ D)
    (spanD : ∀ i, Submodule.span ℂ (Set.range ((r i).comp inc)) = ⊤)
    (full : ∀ i, Submodule.span ℂ (Set.range (π i)) = ⊤)
    (u : E) : ∃ d : D, ∀ i, r i u = r i (inc d) :=
  largeMatrixCommon inc r π act hm
    (fun i => largeMatrixGround inc (r i) (π i) (act i) hm (hmax i) (spanD i) (full i)) u

end Q484.Curve
