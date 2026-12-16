import Q484.Crystal.TraceTransportTruncIntegral

namespace Q484.Crystal
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {I : Ideal R} (h : DividedPowers I)
  {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)

private theorem trunc_rep (a : AdjoinRoot (X^N : R[X])) :
    ∃ p : R[X], AdjoinRoot.mk (X^N : R[X]) p = a := by
  induction a using AdjoinRoot.induction_on with
  | ih p => exact ⟨p,rfl⟩

private def truncConst (s : R) (a : AdjoinRoot (X^N : R[X])) : R :=
  pdAtZero h s (trunc_rep a).choose

include pos hN in
private theorem trunc_const_mk (s : R) (P : R[X]) :
    truncConst h s (AdjoinRoot.mk (X^N : R[X]) P) = pdAtZero h s P :=
  trace_pd_trunc_zero h pos hN s _ _ (trunc_rep _).choose_spec

def traceTruncIntegral (pos : 0 < N) (hN : (N : R) = 0) (s : R) :
    AdjoinRoot (X^N : R[X]) →ₗ[R] R where
  toFun := truncConst h s
  map_add' a b := by
    obtain ⟨P,rfl⟩ := trunc_rep a
    obtain ⟨Q,rfl⟩ := trunc_rep b
    rw [← map_add,trunc_const_mk h pos hN,trunc_const_mk h pos hN,
      trunc_const_mk h pos hN,map_add]
  map_smul' a b := by
    obtain ⟨P,rfl⟩ := trunc_rep b
    have e : a • AdjoinRoot.mk (X^N : R[X]) P =
        AdjoinRoot.mk (X^N : R[X]) (a • P) := by
      rw [smul_eq_C_mul,map_mul,Algebra.smul_def]
      rfl
    rw [e,trunc_const_mk h pos hN,trunc_const_mk h pos hN,map_smul,RingHom.id_apply]

@[simp] theorem trace_trunc_integral_mk (s : R) (P : R[X]) :
    traceTruncIntegral h pos hN s (AdjoinRoot.mk (X^N : R[X]) P) = pdAtZero h s P :=
  trunc_const_mk h pos hN s P

def traceTruncBetween (pos : 0 < N) (hN : (N : R) = 0) (s t : R) :
    AdjoinRoot (X^N : R[X]) →ₗ[R] R :=
  traceTruncIntegral h pos hN t - traceTruncIntegral h pos hN s

theorem trace_trunc_between_mk {s t : R} (hs : s ∈ I) (ht : t ∈ I) (P : R[X]) :
    traceTruncBetween h pos hN s t (AdjoinRoot.mk (X^N : R[X]) P) =
    pdEvaluate h (t-s) (pdIntegral s P) := by
  rw [traceTruncBetween,LinearMap.sub_apply,trace_trunc_integral_mk,
    trace_trunc_integral_mk,trace_pd_between h hs ht]

theorem trace_trunc_triangle (s t u : R) :
    traceTruncBetween h pos hN s u =
    traceTruncBetween h pos hN s t + traceTruncBetween h pos hN t u := by
  unfold traceTruncBetween
  abel

end
end Q484.Crystal
