import Q484.Readout.ActualPeriod
import Q484.Readout.MarkedRow

namespace Q484.Readout
open Matrix

variable {Idx V C D : Type} [Fintype Idx] [DecidableEq Idx]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup C] [AddCommGroup D]

theorem tangent_row {N : ℕ} [NeZero N]
    (k : D →+ C) (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : V) (Q : D) (hQ : k Q = exp ((N : ℂ)⁻¹ • u))
    (label : (Idx → ZMod N) →+ D)
    (hl : ∀ v, k (label v) = periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v)
    (t : V ≃ₗ[ℂ] (Idx → ℂ)) (x : ℕ) (w : Idx → ℤ) (S : Idx → Idx → ℤ) :
    k (x • Q + label (fun i => (w i : ZMod N))) =
      exp (t.symm ((N : ℂ)⁻¹ • ((x : ℂ) • t u + periodMatrix e t *ᵥ (fun i => (w i : ℂ))))) ∧
    ∀ j, k (label (fun i => (S j i : ZMod N))) =
      exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => (S j i : ℂ))))) := by
  simpa only [periodMatrix_apply, map_smul, map_add, LinearEquiv.symm_apply_apply] using
    marked_row k e exp ker u Q hQ label hl x w S

end Q484.Readout
