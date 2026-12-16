import Q484.Crystal.TraceTransportCompleteConnection

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 8500000
local notation "J" => Ideal.span {(p:R)}
noncomputable section

def traceCompleteConnection (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (d : Derivation ℤ_[p] R R) : Matrix (Fin 2) (Fin 2) R :=
  Classical.choose (trace_transport_complete_connection A hu d).exists

theorem trace_complete_connection_reduce (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (d : Derivation ℤ_[p] R R) (n : ℕ) :
    (traceCompleteConnection A hu d).map (Ideal.Quotient.mk (J^(n+1))) =
      traceLevelConnection A hu d n :=
  Classical.choose_spec (trace_transport_complete_connection A hu d).exists n

theorem trace_transport_complete_horizontal (A W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [W.IsElliptic] (hu : ¬ IsUnit (p:R)) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ J) (h₂ : W.a₂-A.a₂^(p^r) ∈ J)
    (h₃ : W.a₃-A.a₃^(p^r) ∈ J) (h₄ : W.a₄-A.a₄^(p^r) ∈ J)
    (h₆ : W.a₆-A.a₆^(p^r) ∈ J) :
    ∃ F : Matrix (Fin 2) (Fin 2) R,
      (∀ n N : ℕ, ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) N
        (A.map (Ideal.Quotient.mk (J^(n+1)))) (W.map (Ideal.Quotient.mk (J^(n+1)))) (p^r),
      F.map (Ideal.Quotient.mk (J^(n+1))) = P.matrix) ∧
      ∀ d : Derivation ℤ_[p] R R, F.map d = traceCompleteConnection W hu d * F -
        F * traceCompleteConnection A hu d := by
  obtain ⟨F,hF,_⟩ := trace_transport_complete_frob A W hu r h₁ h₂ h₃ h₄ h₆
  refine ⟨F,hF,?_⟩
  intro d
  have lvl (n : ℕ) :
      (F.map d).map (Ideal.Quotient.mk (J^(n+1))) =
        (traceCompleteConnection W hu d * F - F * traceCompleteConnection A hu d).map
          (Ideal.Quotient.mk (J^(n+1))) := by
    letI := trace_transport_matrix_nontrivial hu n
    let f := Ideal.Quotient.mk (J^(n+1))
    let δ := Classical.choose (trace_transport_matrix_derivation p d n)
    have hd : (F.map d).map f = (F.map f).map δ :=
      Matrix.ext fun i j => (Classical.choose_spec (trace_transport_matrix_derivation p d n)
        (F i j)).symm
    have red (a b : R) (h : a-b^(p^r) ∈ J) :
        f a - (f b)^(p^r) ∈ Ideal.span {(p : R ⧸ J^(n+1))} := by
      obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp h
      exact Ideal.mem_span_singleton.mpr ⟨f x,by rw [← map_pow,← map_sub,hx,map_mul,map_natCast]⟩
    obtain ⟨P⟩ := trace_transport_matrix_reduction A W hu r h₁ h₂ h₃ h₄ h₆ n
    rw [hd,Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,trace_complete_connection_reduce,
      trace_complete_connection_reduce,hF n _ P]
    exact trace_transport_frob_horizontal (A.map f) (W.map f) (trace_transport_matrix_nil R p n) r
      (red _ _ h₁) (red _ _ h₂) (red _ _ h₃) (red _ _ h₄) (red _ _ h₆) P δ
    exact fun _ _ => map_sub f _ _
  funext i
  apply IsHausdorff.funext' J
  intro n j
  apply Ideal.Quotient.eq.mpr
  exact Ideal.pow_le_pow_right (I := J) n.le_succ
    (Ideal.Quotient.eq.mp (congrArg (fun M => M i j) (lvl n)))

end
end Q484.Crystal


