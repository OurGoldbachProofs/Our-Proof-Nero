import Q484.Crystal.TraceTransportMatrixCompletion
import Q484.Crystal.TraceTransportMatrixReduction
import Q484.Crystal.TraceTransportMatrixFactorPD
import Q484.Crystal.TraceTransportMatrixScalarEq

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 6500000
local notation "J" => Ideal.span {(p:R)}

theorem trace_transport_complete_frob (A W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [W.IsElliptic] (hu : ¬ IsUnit (p:R)) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ J) (h₂ : W.a₂-A.a₂^(p^r) ∈ J)
    (h₃ : W.a₃-A.a₃^(p^r) ∈ J) (h₄ : W.a₄-A.a₄^(p^r) ∈ J)
    (h₆ : W.a₆-A.a₆^(p^r) ∈ J) :
    ∃! F : Matrix (Fin 2) (Fin 2) R, ∀ n N : ℕ,
      ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) N
        (A.map (Ideal.Quotient.mk (J^(n+1)))) (W.map (Ideal.Quotient.mk (J^(n+1)))) (p^r),
      F.map (Ideal.Quotient.mk (J^(n+1))) = P.matrix := by
  let P := fun n : ℕ => Classical.choice
    (trace_transport_matrix_reduction A W hu r h₁ h₂ h₃ h₄ h₆ n)
  obtain ⟨F,hF,uniq⟩ := trace_transport_matrix_completion R p (fun n => (P n).matrix)
    (fun n m hnm => TraceFrobAction.matrix_map_factor (A := A) (W := W) _
      (trace_transport_matrix_factor_pd p (Ideal.pow_le_pow_right (Nat.succ_le_succ hnm)))
      (P m) (P n))
  refine ⟨F,?_,fun G hG => uniq G (fun n => hG n _ (P n))⟩
  intro n N Q
  rw [hF n]
  have h := TraceFrobAction.matrix_map_factor (A := A) (W := W) (le_refl (J^(n+1)))
    (trace_transport_matrix_factor_pd p _) (P n) Q
  have e : Ideal.Quotient.factor (le_refl (J^(n+1))) = RingHom.id (R ⧸ J^(n+1)) := by
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [e] at h
  exact h

end Q484.Crystal
