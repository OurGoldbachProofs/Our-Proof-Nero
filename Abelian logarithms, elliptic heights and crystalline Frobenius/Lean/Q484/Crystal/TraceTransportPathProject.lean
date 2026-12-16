import Q484.Crystal.TraceTransportTruncEval
import Q484.Crystal.TraceTransportTruncPath
import Q484.Crystal.TraceTransportPDShift

namespace Q484.Crystal
open Polynomial KaehlerDifferential

variable (A : Type*) [CommRing A] {N M : ℕ}

noncomputable def traceTruncProject (le : N ≤ M) :
    AdjoinRoot (X^M : A[X]) →ₐ[A] AdjoinRoot (X^N : A[X]) :=
  traceTruncLift A M (AdjoinRoot.root (X^N : A[X]))
    (pow_eq_zero_of_le le (trace_trunc_root_pow A N))

@[simp] theorem trace_trunc_project_root (le : N ≤ M) :
    traceTruncProject A le (AdjoinRoot.root _) = AdjoinRoot.root (X^N : A[X]) :=
  trace_trunc_lift_root A M _ _

theorem trace_trunc_project_mk (le : N ≤ M) (P : A[X]) :
    traceTruncProject A le (AdjoinRoot.mk (X^M : A[X]) P) =
      AdjoinRoot.mk (X^N : A[X]) P := by
  rw [trace_trunc_mk_map,trace_trunc_project_root,AdjoinRoot.aeval_eq]

variable {A} {I : Ideal A}

theorem trace_root_deriv_project (le : N ≤ M) (hN : (N : A) = 0) (hM : (M : A) = 0)
    (z : AdjoinRoot (X^M : A[X])) :
    traceRootDeriv hN (traceTruncProject A le z) =
      traceTruncProject A le (traceRootDeriv hM z) := by
  induction z using AdjoinRoot.induction_on with
  | ih P => rw [trace_trunc_project_mk,trace_root_deriv_mk,trace_root_deriv_mk,trace_trunc_project_mk]

theorem trace_trunc_project_endpoint (h : DividedPowers I) (le : N ≤ M)
    (pos : 0 < N) (hN : (N : A) = 0) (s : AdjoinRoot (X^M : A[X]) →ₐ[A] A)
    (hs : s (AdjoinRoot.root _) ∈ I) :
    ∃ e : AdjoinRoot (X^N : A[X]) →ₐ[A] A,
      e (AdjoinRoot.root _) = s (AdjoinRoot.root _) ∧
      ∀ z, e (traceTruncProject A le z) = s z := by
  have hn : s (AdjoinRoot.root _) ^ N = 0 := by
    simpa only [zero_add] using trace_transport_pd_shift h _ hs N hN 0 (zero_pow pos.ne')
  refine ⟨traceTruncEval N _ hn,trace_trunc_eval_root N _ hn,?_⟩
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih P => rw [trace_trunc_project_mk,trace_trunc_eval_mk,trace_trunc_eval_poly]

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R A] [Algebra R B]

theorem trace_trunc_form_project (le : N ≤ M) (hN : (N : A) = 0) (hM : (M : A) = 0)
    (f : B →ₐ[R] AdjoinRoot (X^M : A[X])) (w : Ω[B⁄R]) :
    traceTruncForm hN (((traceTruncProject A le).restrictScalars R).comp f) w =
      traceTruncProject A le (traceTruncForm hM f w) := by
  have hr : traceRootDeriv hN (AdjoinRoot.root (X^N : A[X])) = 1 := by
    simpa only [AdjoinRoot.mk_X,derivative_X,map_one] using trace_root_deriv_mk hN X
  rw [trace_trunc_form_chain hM hN,trace_trunc_project_root,hr,mul_one]

end Q484.Crystal
