import Q484.Crystal.TraceTransportConnection
import Q484.Crystal.TraceTransportCompleteFrob
import Q484.Crystal.TraceTransportVariationMap
import Q484.Crystal.TraceTransportMatrixDerivation
import Q484.Crystal.TraceTransportMatrixDerivFactor

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 7500000
local notation "J" => Ideal.span {(p:R)}
noncomputable section

def traceLevelConnection (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (d : Derivation ℤ_[p] R R) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) (R ⧸ J^(n+1)) := by
  letI := trace_transport_matrix_nontrivial hu n
  exact traceTransportConnection (A.map (Ideal.Quotient.mk (J^(n+1))))
    (trace_transport_matrix_nil R p n) (Classical.choose (trace_transport_matrix_derivation p d n))

theorem trace_transport_complete_connection (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (d : Derivation ℤ_[p] R R) :
    ∃! M : Matrix (Fin 2) (Fin 2) R,
      ∀ n : ℕ, M.map (Ideal.Quotient.mk (J^(n+1))) = traceLevelConnection A hu d n := by
  apply trace_transport_matrix_completion R p
  intro n m hnm
  letI := trace_transport_matrix_nontrivial hu n
  letI := trace_transport_matrix_nontrivial hu m
  let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := J) (Nat.succ_le_succ hnm))
  have e : (A.map (Ideal.Quotient.mk (J^(m+1)))).map f =
      A.map (Ideal.Quotient.mk (J^(n+1))) := by
    exact congrArg (fun a : R →+* R ⧸ J^(n+1) => A.map a)
      (Ideal.Quotient.factor_comp_mk (Ideal.pow_le_pow_right (I := J) (Nat.succ_le_succ hnm)))
  have comm := trace_transport_matrix_deriv_factor
    (Ideal.pow_le_pow_right (I := J) (Nat.succ_le_succ hnm)) d _ _
    (Classical.choose_spec (trace_transport_matrix_derivation p d m))
    (Classical.choose_spec (trace_transport_matrix_derivation p d n))
  exact TraceFrobAction.variation_map
    (trace_transport_matrix_factor_pd p (Ideal.pow_le_pow_right (I := J) (Nat.succ_le_succ hnm)))
    comm e (traceTransportVariation _ (trace_transport_matrix_nil R p m)
      (Classical.choose (trace_transport_matrix_derivation p d m)))
    (traceTransportVariation _ (trace_transport_matrix_nil R p n)
      (Classical.choose (trace_transport_matrix_derivation p d n)))

end
end Q484.Crystal
