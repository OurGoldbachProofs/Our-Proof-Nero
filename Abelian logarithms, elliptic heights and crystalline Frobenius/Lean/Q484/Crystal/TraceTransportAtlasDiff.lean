import Q484.Crystal.TraceTransportPathAtlas

namespace Q484.Crystal
open Polynomial
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {I : Ideal A} {N : ℕ} {J : Type*}

theorem trace_atlas_diff (Q : TracePathAtlas R A B I N J) (i : J) (w : B) :
    Q.path i w - algebraMap A (AdjoinRoot (X^N : A[X])) (Q.f i w) ∈
      Ideal.span {AdjoinRoot.root (X^N : A[X])} := by
  let K := Ideal.span {AdjoinRoot.root (X^N : A[X])}
  let q := Ideal.Quotient.mkₐ A K
  let g := (Algebra.ofId A (AdjoinRoot (X^N : A[X]))).comp (Q.ev i i)
  have he : q = q.comp g := by
    apply AdjoinRoot.algHom_ext
    have hz : q (AdjoinRoot.root (X^N : A[X])) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hz,AlgHom.comp_apply]
    unfold g
    rw [AlgHom.comp_apply,Q.zero,map_zero,map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,sub_eq_zero]
  have h := DFunLike.congr_fun he (Q.path i w)
  rw [AlgHom.comp_apply] at h
  unfold g at h
  rw [AlgHom.comp_apply,Q.target] at h
  exact h

end Q484.Crystal
