import Q484.Crystal.TraceTransportCompleteComp

namespace Q484.Crystal
open WeierstrassCurve
universe u
set_option maxHeartbeats 3000000

private theorem matrix_id_of_same {B : Type u} [CommRing B] {I : Ideal B}
    {g : DividedPowers I} {N a : ℕ} {A W : WeierstrassCurve.Affine B}
    [A.IsElliptic] [W.IsElliptic] (P : TraceFrobAction g N A W a)
    (eq : W = A) (ha : a = 1) : P.matrix = 1 := by
  subst W a
  exact P.matrix_id

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
local notation "J" => Ideal.span {(p:R)}
theorem trace_complete_frob_id_of_eq (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic]
    (hu : ¬ IsUnit (p:R))
    (h₁ : W.a₁-A.a₁^(p^0) ∈ J) (h₂ : W.a₂-A.a₂^(p^0) ∈ J)
    (h₃ : W.a₃-A.a₃^(p^0) ∈ J) (h₄ : W.a₄-A.a₄^(p^0) ∈ J)
    (h₆ : W.a₆-A.a₆^(p^0) ∈ J) (n : ℕ)
    (eq : W.map (Ideal.Quotient.mk (J^(n+1))) = A.map (Ideal.Quotient.mk (J^(n+1)))) :
    (traceCompleteFrob A W hu 0 h₁ h₂ h₃ h₄ h₆).map (Ideal.Quotient.mk (J^(n+1))) = 1 := by
  obtain ⟨P⟩ := trace_transport_matrix_reduction A W hu 0 h₁ h₂ h₃ h₄ h₆ n
  rw [trace_complete_frob_reduce A W hu 0 h₁ h₂ h₃ h₄ h₆ n _ P]
  exact matrix_id_of_same P eq (pow_zero p)

theorem trace_complete_frob_id (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic]
    (hu : ¬ IsUnit (p:R))
    (h₁ : W.a₁-A.a₁^(p^0) ∈ J) (h₂ : W.a₂-A.a₂^(p^0) ∈ J)
    (h₃ : W.a₃-A.a₃^(p^0) ∈ J) (h₄ : W.a₄-A.a₄^(p^0) ∈ J)
    (h₆ : W.a₆-A.a₆^(p^0) ∈ J) (n : ℕ)
    (e₁ : W.a₁-A.a₁ ∈ J^(n+1)) (e₂ : W.a₂-A.a₂ ∈ J^(n+1))
    (e₃ : W.a₃-A.a₃ ∈ J^(n+1)) (e₄ : W.a₄-A.a₄ ∈ J^(n+1))
    (e₆ : W.a₆-A.a₆ ∈ J^(n+1)) :
    (traceCompleteFrob A W hu 0 h₁ h₂ h₃ h₄ h₆).map (Ideal.Quotient.mk (J^(n+1))) = 1 := by
  apply trace_complete_frob_id_of_eq A W hu h₁ h₂ h₃ h₄ h₆ n
  rw [WeierstrassCurve.ext_iff]
  simp only [Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆]
  exact ⟨Ideal.Quotient.eq.mpr e₁,Ideal.Quotient.eq.mpr e₂,Ideal.Quotient.eq.mpr e₃,
    Ideal.Quotient.eq.mpr e₄,Ideal.Quotient.eq.mpr e₆⟩

end Q484.Crystal


