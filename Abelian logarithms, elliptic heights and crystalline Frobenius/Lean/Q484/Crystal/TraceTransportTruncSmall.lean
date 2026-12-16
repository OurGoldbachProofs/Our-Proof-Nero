import Q484.Crystal.TraceTransportTruncPath
import Q484.Crystal.TraceTransportTruncEval
import Q484.Crystal.PDSectionSmall

namespace Q484.Crystal
open Polynomial KaehlerDifferential

variable {A : Type*} [CommRing A] {I : Ideal A} (h : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : A) = 0)

private theorem trace_small_coeff (s : A) (P : A[X]) : pdExpansion s P 0 = P.eval s := by
  rw [pdExpansion_apply, Nat.factorial_zero, Nat.cast_one, mul_one]
  change (P.comp (X + C s)).coeff 0 = _
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]

theorem trace_trunc_integral_small (s : A) (hs : s ∈ I)
    (high : ∀ n : ℕ, 2 ≤ n → h.dpow n s = 0) (x : AdjoinRoot (X^N : A[X])) :
    traceTruncIntegral h pos hN s x = traceTruncEval N 0 (zero_pow pos.ne') x * s := by
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_trunc_integral_mk, trace_trunc_eval_mk]
    change pdEvaluate h s (pdPrimitive (pdExpansion 0 P)) = _
    rw [pd_first_order h s hs high, trace_small_coeff]

theorem trace_trunc_between_small (s t : AdjoinRoot (X^N : A[X]) →ₐ[A] A)
    (hs : s (AdjoinRoot.root _) ∈ I) (ht : t (AdjoinRoot.root _) ∈ I)
    (high : ∀ n : ℕ, 2 ≤ n → h.dpow n (t (AdjoinRoot.root _) - s (AdjoinRoot.root _)) = 0)
    (x : AdjoinRoot (X^N : A[X])) :
    traceTruncBetween h pos hN (s (AdjoinRoot.root _)) (t (AdjoinRoot.root _)) x =
      s x * (t (AdjoinRoot.root _) - s (AdjoinRoot.root _)) := by
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_trunc_between_mk h pos hN hs ht, pdIntegral,
      pd_first_order h _ (I.sub_mem ht hs) high, trace_small_coeff, trace_trunc_eval_poly]

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R A] [Algebra R B]

theorem trace_path_integral_small_between (f : B →ₐ[R] AdjoinRoot (X^N : A[X]))
    (s t : AdjoinRoot (X^N : A[X]) →ₐ[A] A)
    (hs : s (AdjoinRoot.root _) ∈ I) (ht : t (AdjoinRoot.root _) ∈ I)
    (high : ∀ n : ℕ, 2 ≤ n → h.dpow n (t (AdjoinRoot.root _) - s (AdjoinRoot.root _)) = 0)
    (x y : B) :
    tracePathIntegral h pos hN f (s (AdjoinRoot.root _)) (t (AdjoinRoot.root _))
      (x • D R B y) = s (f x) * (t (f y) - s (f y)) := by
  rw [← trace_path_integral_exact h pos hN f s t hs ht y]
  simp only [tracePathIntegral, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    trace_trunc_form_pair, trace_trunc_form_D,
    trace_trunc_between_small h pos hN s t hs ht high, map_mul, mul_assoc]

theorem trace_path_integral_small (f : B →ₐ[R] AdjoinRoot (X^N : A[X]))
    (s : A) (hs : s ∈ I) (high : ∀ n : ℕ, 2 ≤ n → h.dpow n s = 0)
    (hpow : s^N = 0) (x y : B) :
    tracePathIntegral h pos hN f 0 s (x • D R B y) =
      traceTruncEval N 0 (zero_pow pos.ne') (f x) *
        (traceTruncEval N s hpow (f y) - traceTruncEval N 0 (zero_pow pos.ne') (f y)) := by
  simpa only [trace_trunc_eval_root] using
    trace_path_integral_small_between h pos hN f (traceTruncEval N 0 (zero_pow pos.ne'))
      (traceTruncEval N s hpow) (by rw [trace_trunc_eval_root]; exact I.zero_mem)
      (by rw [trace_trunc_eval_root]; exact hs)
      (by simpa only [trace_trunc_eval_root, sub_zero] using high) x y

end Q484.Crystal
