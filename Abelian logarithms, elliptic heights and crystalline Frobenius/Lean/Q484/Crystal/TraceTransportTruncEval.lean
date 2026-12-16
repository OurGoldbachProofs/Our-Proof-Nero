import Mathlib

namespace Q484.Crystal
noncomputable section
open Polynomial

theorem trace_trunc_root_pow (R : Type*) [CommRing R] (N : ℕ) :
    AdjoinRoot.root (X^N : R[X]) ^ N = 0 := by
  simpa only [map_pow, AdjoinRoot.mk_X] using (AdjoinRoot.mk_self : AdjoinRoot.mk (X^N : R[X]) (X^N : R[X]) = 0)

def traceTruncLift (R : Type*) [CommRing R] (N : ℕ) {A : Type*} [CommRing A] [Algebra R A]
    (s : A) (hs : s^N = 0) : AdjoinRoot (X^N : R[X]) →ₐ[R] A :=
  AdjoinRoot.liftAlgHom (X^N : R[X]) (Algebra.ofId R A) s
    (by rw [eval₂_pow, eval₂_X, hs])

@[simp] theorem trace_trunc_lift_root (R : Type*) [CommRing R] (N : ℕ)
    {A : Type*} [CommRing A] [Algebra R A] (s : A) (hs : s^N = 0) :
    traceTruncLift R N s hs (AdjoinRoot.root (X^N : R[X])) = s := by
  unfold traceTruncLift
  apply AdjoinRoot.liftAlgHom_root

variable {R : Type*} [CommRing R] (N : ℕ) (s : R) (hs : s^N = 0)
    (u : AdjoinRoot (X^N : R[X])) (hu : u^N = 0)

theorem trace_trunc_pow_of_mem (h : u ∈ Ideal.span {AdjoinRoot.root (X^N : R[X])}) :
    u^N = 0 := by
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp h
  rw [mul_pow, trace_trunc_root_pow, zero_mul]

def traceTruncEval (s : R) (hs : s^N = 0) : AdjoinRoot (X^N : R[X]) →ₐ[R] R :=
  traceTruncLift R N s hs

def traceTruncSubst (u : AdjoinRoot (X^N : R[X])) (hu : u^N = 0) :
    AdjoinRoot (X^N : R[X]) →ₐ[R] AdjoinRoot (X^N : R[X]) :=
  traceTruncLift R N u hu

@[simp] theorem trace_trunc_eval_root :
    traceTruncEval N s hs (AdjoinRoot.root (X^N : R[X])) = s :=
  trace_trunc_lift_root R N s hs

@[simp] theorem trace_trunc_subst_root :
    traceTruncSubst N u hu (AdjoinRoot.root (X^N : R[X])) = u :=
  trace_trunc_lift_root R N u hu

@[simp] theorem trace_trunc_eval_mk (p : R[X]) :
    traceTruncEval N s hs (AdjoinRoot.mk (X^N : R[X]) p) = p.eval s := rfl

theorem trace_trunc_eval_comp :
    (traceTruncEval N s hs).comp (traceTruncSubst N u hu) =
      traceTruncEval N (traceTruncEval N s hs u) (by rw [← map_pow, hu, map_zero]) := by
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.comp_apply, trace_trunc_subst_root, trace_trunc_eval_root]

theorem trace_trunc_eval_subst (z : AdjoinRoot (X^N : R[X])) :
    traceTruncEval N s hs (traceTruncSubst N u hu z) =
      traceTruncEval N (traceTruncEval N s hs u) (by rw [← map_pow, hu, map_zero]) z :=
  DFunLike.congr_fun (trace_trunc_eval_comp N s hs u hu) z

theorem trace_trunc_eval_subst_of_eq (t : R) (ht : t^N = 0)
    (h : traceTruncEval N s hs u = t) (z : AdjoinRoot (X^N : R[X])) :
    traceTruncEval N s hs (traceTruncSubst N u hu z) = traceTruncEval N t ht z := by
  subst t
  exact trace_trunc_eval_subst N s hs u hu z

end
end Q484.Crystal

