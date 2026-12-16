import Q484.Crystal.TraceTransportCompleteFrob
import Q484.Crystal.TraceTransportMatrixSquare

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 8500000
local notation "J" => Ideal.span {(p:R)}
noncomputable section

def traceCompleteFrob (A W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [W.IsElliptic] (hu : ¬ IsUnit (p:R)) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ J) (h₂ : W.a₂-A.a₂^(p^r) ∈ J)
    (h₃ : W.a₃-A.a₃^(p^r) ∈ J) (h₄ : W.a₄-A.a₄^(p^r) ∈ J)
    (h₆ : W.a₆-A.a₆^(p^r) ∈ J) : Matrix (Fin 2) (Fin 2) R :=
  Classical.choose (trace_transport_complete_frob A W hu r h₁ h₂ h₃ h₄ h₆).exists

theorem trace_complete_frob_reduce (A W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [W.IsElliptic] (hu : ¬ IsUnit (p:R)) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ J) (h₂ : W.a₂-A.a₂^(p^r) ∈ J)
    (h₃ : W.a₃-A.a₃^(p^r) ∈ J) (h₄ : W.a₄-A.a₄^(p^r) ∈ J)
    (h₆ : W.a₆-A.a₆^(p^r) ∈ J) (n N : ℕ)
    (P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) N
      (A.map (Ideal.Quotient.mk (J^(n+1)))) (W.map (Ideal.Quotient.mk (J^(n+1)))) (p^r)) :
    (traceCompleteFrob A W hu r h₁ h₂ h₃ h₄ h₆).map (Ideal.Quotient.mk (J^(n+1))) = P.matrix :=
  Classical.choose_spec (trace_transport_complete_frob A W hu r h₁ h₂ h₃ h₄ h₆).exists n N P

theorem trace_complete_frob_comp (A B W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [B.IsElliptic] [W.IsElliptic] (hu : ¬ IsUnit (p:R)) (r s : ℕ)
    (h₁ : B.a₁-A.a₁^(p^r) ∈ J) (h₂ : B.a₂-A.a₂^(p^r) ∈ J)
    (h₃ : B.a₃-A.a₃^(p^r) ∈ J) (h₄ : B.a₄-A.a₄^(p^r) ∈ J)
    (h₆ : B.a₆-A.a₆^(p^r) ∈ J)
    (k₁ : W.a₁-B.a₁^(p^s) ∈ J) (k₂ : W.a₂-B.a₂^(p^s) ∈ J)
    (k₃ : W.a₃-B.a₃^(p^s) ∈ J) (k₄ : W.a₄-B.a₄^(p^s) ∈ J)
    (k₆ : W.a₆-B.a₆^(p^s) ∈ J)
    (l₁ : W.a₁-A.a₁^(p^(r+s)) ∈ J) (l₂ : W.a₂-A.a₂^(p^(r+s)) ∈ J)
    (l₃ : W.a₃-A.a₃^(p^(r+s)) ∈ J) (l₄ : W.a₄-A.a₄^(p^(r+s)) ∈ J)
    (l₆ : W.a₆-A.a₆^(p^(r+s)) ∈ J) :
    traceCompleteFrob A W hu (r+s) l₁ l₂ l₃ l₄ l₆ =
      traceCompleteFrob B W hu s k₁ k₂ k₃ k₄ k₆ * traceCompleteFrob A B hu r h₁ h₂ h₃ h₄ h₆ := by
  apply (trace_transport_complete_frob A W hu (r+s) l₁ l₂ l₃ l₄ l₆).unique
  · exact trace_complete_frob_reduce A W hu (r+s) l₁ l₂ l₃ l₄ l₆
  intro n N H
  obtain ⟨P⟩ := trace_transport_matrix_reduction B W hu s k₁ k₂ k₃ k₄ k₆ n
  obtain ⟨Q⟩ := trace_transport_matrix_reduction A B hu r h₁ h₂ h₃ h₄ h₆ n
  obtain ⟨G⟩ := trace_transport_matrix_reduction A W hu (r+s) l₁ l₂ l₃ l₄ l₆ n
  rw [Matrix.map_mul,trace_complete_frob_reduce B W hu s k₁ k₂ k₃ k₄ k₆ n _ P,
    trace_complete_frob_reduce A B hu r h₁ h₂ h₃ h₄ h₆ n _ Q,
    ← TraceFrobAction.matrix_comp_eq (p := p) (r := r) (s := s) P Q G rfl rfl rfl,
    ← trace_complete_frob_reduce A W hu (r+s) l₁ l₂ l₃ l₄ l₆ n _ G]
  exact trace_complete_frob_reduce A W hu (r+s) l₁ l₂ l₃ l₄ l₆ n N H

end
end Q484.Crystal
