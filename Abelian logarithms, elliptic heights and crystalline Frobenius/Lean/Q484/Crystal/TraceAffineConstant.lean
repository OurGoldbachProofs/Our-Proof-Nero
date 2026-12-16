import Q484.Crystal.TraceEvenOdd
import Q484.Crystal.TraceGlobalRing
import Q484.Crystal.TracePolynomialOrder
import Q484.Crystal.TraceAffineRing

namespace Q484.Crystal

theorem trace_affine_constant {L U : Type*} [Field L] [Field U] [Algebra L U]
    (V : WeierstrassCurve L) (f : U →ₐ[L] LaurentSeries L) (u v : U)
    (ou : (f u).order = -2) (ov : (f v).order = -3)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)
    (x : U) (hx : 0 ≤ (f x).order)
    (regular : ∀ m : Ideal (Algebra.adjoin L ({u,v} : Set U)), m.IsMaximal →
      ∃ d : Algebra.adjoin L ({u,v} : Set U), d ∉ m ∧
        (d : U) * x ∈ Algebra.adjoin L ({u,v} : Set U)) :
    ∃ b : L, x = algebraMap L U b := by
  obtain ⟨A,B,rfl⟩ := trace_affine_ring V u v src x (traceGlobalRing _ x regular)
  exact trace_even_odd f u v ov (trace_polynomial_order f u ou) A B hx

end Q484.Crystal
