import Q484.Readout.Basis

namespace Q484.Readout

variable {Idx V C D : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup C] [AddCommGroup D]

theorem marked_row {N : ℕ} [NeZero N]
    (k : D →+ C) (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : V) (Q : D) (hQ : k Q = exp ((N : ℂ)⁻¹ • u))
    (label : (Idx → ZMod N) →+ D)
    (hl : ∀ v, k (label v) = periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v)
    (x : ℕ) (w : Idx → ℤ) (S : Idx → Idx → ℤ) :
    k (x • Q + label (fun i => (w i : ZMod N))) =
      exp ((N : ℂ)⁻¹ • ((x : ℂ) • u + e (fun i => (w i : ℂ)))) ∧
    ∀ j, k (label (fun i => (S j i : ZMod N))) =
      exp ((N : ℂ)⁻¹ • e (fun i => (S j i : ℂ))) := by
  have hv (v : Idx → ℤ) : k (label (fun i => (v i : ZMod N))) =
      exp ((N : ℂ)⁻¹ • e (fun i => (v i : ℂ))) := by
    rw [hl, periodValue_cast _ ker]
    change exp (e (periodFraction N v)) = _
    rw [← map_smul]
    have h : periodFraction N v = (N : ℂ)⁻¹ • (fun i => (v i : ℂ)) := by
      funext i
      change (v i : ℂ) / N = (N : ℂ)⁻¹ * (v i : ℂ)
      rw [div_eq_mul_inv, mul_comm]
    rw [h]
  refine ⟨?_, fun j => hv (S j)⟩
  rw [map_add, map_nsmul, hQ, hv, ← map_nsmul, ← map_add, smul_add,
    Nat.cast_smul_eq_nsmul, smul_comm (N : ℂ)⁻¹ x]

end Q484.Readout
