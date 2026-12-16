import Q484.Crystal.TraceTransportTruncEval
import Q484.Crystal.TraceTransportTruncPlane

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {R : Type*} [CommRing R] (N : ℕ)

theorem trace_transport_trunc_pair_aux
    (F : AdjoinRoot (X^N : R[X]) → AdjoinRoot (X^N : R[X]) → Prop) (x y a b : R)
    (u : AdjoinRoot (X^N : R[X])) (hu : u ∈ Ideal.span {AdjoinRoot.root (X^N : R[X])})
    (p p' : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X])) :
    let i := algebraMap R (AdjoinRoot (X^N : R[X]))
    let I := Ideal.span {AdjoinRoot.root (X^N : R[X])}
    let σ := traceTruncSubst N u (trace_trunc_pow_of_mem N u hu)
    (∀ v w, F v w → F (σ v) (σ w)) →
    (p.1 ∈ I ∧ p.2 ∈ I ∧ F (i x+p.1) (i y+p.2) ∧
      i b*p.1-i a*p.2 = AdjoinRoot.root (X^N : R[X])) →
    (p'.1 ∈ I ∧ p'.2 ∈ I ∧ F (i x+p'.1) (i y+p'.2) ∧
      i b*p'.1-i a*p'.2 = u) →
    (∃! q : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X]), q.1 ∈ I ∧ q.2 ∈ I ∧ F (i x+q.1) (i y+q.2) ∧
      i b*q.1-i a*q.2 = u) →
    (σ p.1, σ p.2) = p' := by
  intro i I σ hF hp hp' hunique
  have hroot : σ (AdjoinRoot.root (X^N : R[X])) = u := trace_trunc_subst_root N u (trace_trunc_pow_of_mem N u hu)
  have hmem : ∀ v ∈ I, σ v ∈ I := by
    intro v hv
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [map_mul, hroot]
    exact I.mul_mem_right _ hu
  refine hunique.unique ⟨hmem _ hp.1, hmem _ hp.2.1, ?_, ?_⟩ hp'
  · simpa only [i, map_add, AlgHom.commutes] using hF _ _ hp.2.2.1
  · simpa only [i, map_sub, map_mul, AlgHom.commutes, hroot] using congrArg σ hp.2.2.2

theorem trace_transport_trunc_pair
    (W : WeierstrassCurve.Affine R) (x y a b : R)
    (u : AdjoinRoot (X^N : R[X])) (hu : u ∈ Ideal.span {AdjoinRoot.root (X^N : R[X])})
    (p p' : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X])) :
    let i := algebraMap R (AdjoinRoot (X^N : R[X]))
    let I := Ideal.span {AdjoinRoot.root (X^N : R[X])}
    let σ := traceTruncSubst N u (trace_trunc_pow_of_mem N u hu)
    (p.1 ∈ I ∧ p.2 ∈ I ∧ (W.map i).Equation (i x+p.1) (i y+p.2) ∧
      i b*p.1-i a*p.2 = AdjoinRoot.root (X^N : R[X])) →
    (p'.1 ∈ I ∧ p'.2 ∈ I ∧ (W.map i).Equation (i x+p'.1) (i y+p'.2) ∧
      i b*p'.1-i a*p'.2 = u) →
    (∃! q : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X]), q.1 ∈ I ∧ q.2 ∈ I ∧ (W.map i).Equation (i x+q.1) (i y+q.2) ∧
      i b*q.1-i a*q.2 = u) →
    (σ p.1, σ p.2) = p' := by
  intro i I σ hp hp' hunique
  refine trace_transport_trunc_pair_aux N (W.map i).Equation x y a b u hu p p' ?_ hp hp' hunique
  intro v w h
  rw [Affine.equation_iff] at h ⊢
  simpa only [i, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    map_add, map_sub, map_mul, map_pow, map_zero, AlgHom.commutes] using congrArg σ h

theorem trace_transport_trunc_pair_inf
    (W : WeierstrassCurve.Affine R) (x y a b : R)
    (u : AdjoinRoot (X^N : R[X])) (hu : u ∈ Ideal.span {AdjoinRoot.root (X^N : R[X])})
    (p p' : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X])) :
    let i := algebraMap R (AdjoinRoot (X^N : R[X]))
    let I := Ideal.span {AdjoinRoot.root (X^N : R[X])}
    let σ := traceTruncSubst N u (trace_trunc_pow_of_mem N u hu)
    (p.1 ∈ I ∧ p.2 ∈ I ∧ (fun v w => pdInfinityEq (W.map i) v w = 0) (i x+p.1) (i y+p.2) ∧
      i b*p.1-i a*p.2 = AdjoinRoot.root (X^N : R[X])) →
    (p'.1 ∈ I ∧ p'.2 ∈ I ∧ (fun v w => pdInfinityEq (W.map i) v w = 0) (i x+p'.1) (i y+p'.2) ∧
      i b*p'.1-i a*p'.2 = u) →
    (∃! q : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X]), q.1 ∈ I ∧ q.2 ∈ I ∧ (fun v w => pdInfinityEq (W.map i) v w = 0) (i x+q.1) (i y+q.2) ∧
      i b*q.1-i a*q.2 = u) →
    (σ p.1, σ p.2) = p' := by
  intro i I σ hp hp' hunique
  refine trace_transport_trunc_pair_aux N (fun v w => pdInfinityEq (W.map i) v w = 0) x y a b u hu p p' ?_ hp hp' hunique
  intro v w h
  change pdInfinityEq (W.map i) v w = 0 at h
  simpa only [pdInfinityEq, Algebra.algebraMap_self_apply, i, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    map_add, map_sub, map_mul, map_pow, map_zero, AlgHom.commutes] using congrArg σ h

end Q484.Crystal

