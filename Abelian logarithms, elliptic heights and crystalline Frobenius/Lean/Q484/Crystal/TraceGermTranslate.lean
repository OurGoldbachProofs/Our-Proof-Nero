import Q484.Crystal.TraceFunctionGerm
import Q484.Crystal.TraceOrderTranslate

namespace Q484.Crystal
open Filter

variable {L U D P Q : Type*} [Field L] [Field U] [Field D] [Algebra L U] [Algebra L D]
    [AddGroup P] [AddGroup Q] [Infinite P]

theorem trace_germ_translate (F : P → U →ₐ[L] LaurentSeries L)
    (G : Q → D →ₐ[L] LaurentSeries L)
    (σ : P → U →ₐ[L] U) (τ : Q → D →ₐ[L] D)
    (A : ∀ p q z, F p (σ q z) = F (p + q) z)
    (B : ∀ p q z, G p (τ q z) = G (p + q) z)
    (φ : P →+ Q) (pull : D →ₐ[L] U)
    (hreg : ∀ z, ∀ᶠ p in cofinite, 0 ≤ (F p z).order)
    (eval : ∀ z, ∀ᶠ p in cofinite, (F p (pull z)).coeff 0 = (G (φ p) z).coeff 0) :
    ∀ p z, σ p (pull z) = pull (τ (φ p) z) := by
  intro p z
  apply trace_function_injective F hreg
  apply Germ.coe_eq.mpr
  have inj : Function.Injective (fun q : P => q + p) := fun _ _ h => add_right_cancel h
  filter_upwards [inj.tendsto_cofinite.eventually (eval z), eval (τ (φ p) z)] with q hs ht
  change (F (q + p) (pull z)).coeff 0 = (G (φ (q + p)) z).coeff 0 at hs
  rw [A, hs, map_add, ht, B]

end Q484.Crystal
