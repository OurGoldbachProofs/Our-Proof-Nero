import Q484.Crystal.TraceTransportUUnique
import Q484.Crystal.KahlerSmooth

namespace Q484.Crystal
open Polynomial
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {N : ℕ} {I : Ideal A}
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "ι" => algebraMap A T
local notation "S" => AdjoinRoot.root (X^N : A[X])

theorem trace_transport_path_diff (s : T →ₐ[A] A) (hs : s S = 0) (z : T) :
    z - ι (s z) ∈ Ideal.span {S} := by
  let K := Ideal.span {S}
  let q := Ideal.Quotient.mkₐ A K
  let g := (Algebra.ofId A T).comp s
  have he : q = q.comp g := by
    apply AdjoinRoot.algHom_ext
    have hz : q S = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hz,AlgHom.comp_apply]
    unfold g
    rw [AlgHom.comp_apply,hs,map_zero,map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun he z

theorem trace_transport_path_mem (s : T →ₐ[A] A) (hs : s S ∈ I)
    (z : T) (hz : z ∈ Ideal.span {S}) : s z ∈ I := by
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
  rw [map_mul]
  exact I.mul_mem_right _ hs

variable (W : WeierstrassCurve.Affine R)
local notation "xx" => AdjoinRoot.of W.polynomial X
local notation "yy" => AdjoinRoot.root W.polynomial

set_option maxHeartbeats 1300000 in
theorem trace_path_reparam_u (x y a b : A)
    (base : (W.map (algebraMap R A)).Equation x y)
    (bez : let V := W.map (algebraMap R A)
      a*(V.a₁*y-(3*x^2+2*V.a₂*x+V.a₄))+b*(2*y+V.a₁*x+V.a₃) = 1)
    (path : W.CoordinateRing →ₐ[R] T)
    (hm : path xx-ι x ∈ Ideal.span {S} ∧ path yy-ι y ∈ Ideal.span {S})
    (hc : ι b*(path xx-ι x)-ι a*(path yy-ι y) = S)
    (f : W.CoordinateRing →ₐ[R] T) (s : T →ₐ[A] A) (hs : s S = 0)
    (hx : s (f xx) = x) (hy : s (f yy) = y) :
    ∃ σ : T →ₐ[A] T, (σ.restrictScalars R).comp path = f ∧
      σ S = ι b*(f xx-ι x)-ι a*(f yy-ι y) ∧ σ S ∈ Ideal.span {S} ∧ s (σ S) = 0 := by
  have mx := trace_transport_path_diff s hs (f xx)
  have my := trace_transport_path_diff s hs (f yy)
  rw [hx] at mx
  rw [hy] at my
  let t := ι b*(f xx-ι x)-ι a*(f yy-ι y)
  let K := Ideal.span {S}
  have mt : t ∈ K := K.sub_mem (K.mul_mem_left _ mx) (K.mul_mem_left _ my)
  let σ := traceTruncSubst N t (trace_trunc_pow_of_mem N t mt)
  have root : σ S = t := trace_trunc_subst_root N _ _
  have mem (w : T) (z : A) (hw : w-ι z ∈ K) : σ w-ι z ∈ K := by
    have e : σ (w-ι z) ∈ K := by
      obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hw
      rw [hv,map_mul,root]
      exact K.mul_mem_right _ mt
    simpa only [map_sub,AlgHom.commutes] using e
  refine ⟨σ,?_,root,root.symm ▸ mt,?_⟩
  · refine trace_transport_u_unique W x y a b base bez t mt _ _
      ⟨mem _ _ hm.1,mem _ _ hm.2,?_⟩ ⟨mx,my,rfl⟩
    change ι b*(σ (path xx)-ι x)-ι a*(σ (path yy)-ι y) = t
    simpa only [map_sub,map_mul,AlgHom.commutes,root] using congrArg σ hc
  · rw [root]
    simp only [t,map_sub,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply,hx,hy,
      sub_self,mul_zero]

end Q484.Crystal
