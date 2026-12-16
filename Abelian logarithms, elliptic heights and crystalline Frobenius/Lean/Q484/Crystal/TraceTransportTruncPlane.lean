import Q484.Crystal.TraceTransportPlane

namespace Q484.Crystal

open Polynomial WeierstrassCurve
variable {A : Type*} [CommRing A]

theorem trace_transport_plane_pair (I : Ideal A) (fx fy a b s x y : A) (F : A → A → Prop)
    (bez : a*fx+b*fy = 1) (hs : s ∈ I)
    (solve : ∃! r : A, r ∈ I ∧ F (x+fy*s+a*r) (y+(-fx)*s+b*r)) :
    ∃! p : A × A, p.1 ∈ I ∧ p.2 ∈ I ∧ F (x+p.1) (y+p.2) ∧ b*p.1-a*p.2 = s := by
  obtain ⟨r,⟨hr,he⟩,hu⟩ := solve
  refine ⟨(fy*s+a*r,(-fx)*s+b*r),⟨I.add_mem (I.mul_mem_left _ hs) (I.mul_mem_left _ hr),
    I.add_mem (I.mul_mem_left _ hs) (I.mul_mem_left _ hr),?_,?_⟩,?_⟩
  · simpa only [add_assoc] using he
  · change b*(fy*s+a*r)-a*((-fx)*s+b*r) = s
    linear_combination s * bez
  · rintro ⟨u,v⟩ ⟨hu',hv',hf,hp⟩
    change b*u-a*v = s at hp
    obtain ⟨eu,ev⟩ := trace_transport_plane_split fx fy a b u v bez
    rw [hp] at eu ev
    have er : fx*u+fy*v = r := by
      apply hu
      refine ⟨I.add_mem (I.mul_mem_left _ hu') (I.mul_mem_left _ hv'),?_⟩
      rw [add_assoc x,add_assoc y,eu,ev]
      exact hf
    rw [er] at eu ev
    exact Prod.ext eu.symm ev.symm

variable (R : Type*) [CommRing R] (N : ℕ)

theorem trace_transport_trunc_nil :
    ∀ z ∈ Ideal.span {AdjoinRoot.root (X^N : R[X])}, IsNilpotent z := by
  intro z hz
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
  have h : AdjoinRoot.root (X^N : R[X]) ^ N = 0 := by
    simpa only [map_pow,AdjoinRoot.mk_X] using AdjoinRoot.mk_self (f := (X^N : R[X]))
  exact ⟨N,by rw [mul_pow,h,zero_mul]⟩

variable {R}

theorem trace_transport_trunc_plane (W : WeierstrassCurve.Affine R) (x y a b : R)
    (base : W.Equation x y)
    (bez : a*(W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄))+b*(2*y+W.a₁*x+W.a₃) = 1) :
    let i := algebraMap R (AdjoinRoot (X^N : R[X]))
    let s := AdjoinRoot.root (X^N : R[X])
    ∃! p : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X]),
      p.1 ∈ Ideal.span {s} ∧ p.2 ∈ Ideal.span {s} ∧
      (W.map i).Equation (i x+p.1) (i y+p.2) ∧ i b*p.1-i a*p.2 = s := by
  intro i s
  have hs : s ∈ Ideal.span {s} := Ideal.subset_span (Set.mem_singleton s)
  have hb := congrArg i bez
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] at hb
  exact trace_transport_plane_pair _ _ _ (i a) (i b) s (i x) (i y) (W.map i).Equation hb hs
    (trace_transport_plane _ (trace_transport_trunc_nil R N) (W.map i)
      (i x) (i y) (i a) (i b) s (base.map i) hb hs)

theorem trace_transport_trunc_plane_inf (W : WeierstrassCurve.Affine R) (x z a b : R)
    (base : pdInfinityEq W x z = 0)
    (bez : a*pdInfinityFx W x z+b*pdInfinityFz W x z = 1) :
    let i := algebraMap R (AdjoinRoot (X^N : R[X]))
    let s := AdjoinRoot.root (X^N : R[X])
    ∃! p : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X]),
      p.1 ∈ Ideal.span {s} ∧ p.2 ∈ Ideal.span {s} ∧
      pdInfinityEq (W.map i) (i x+p.1) (i z+p.2) = 0 ∧ i b*p.1-i a*p.2 = s := by
  intro i s
  have hs : s ∈ Ideal.span {s} := Ideal.subset_span (Set.mem_singleton s)
  have he : pdInfinityEq (W.map i) (i x) (i z) = 0 := by
    simpa only [pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply,map_add,map_sub,map_mul,map_pow,map_zero] using congrArg i base
  have hb : i a*pdInfinityFx (W.map i) (i x) (i z)+i b*pdInfinityFz (W.map i) (i x) (i z) = 1 := by
    simpa only [pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using
      congrArg i bez
  exact trace_transport_plane_pair _ _ _ (i a) (i b) s (i x) (i z)
    (fun u v => pdInfinityEq (W.map i) u v = 0) hb hs
    (trace_transport_plane_inf _ (trace_transport_trunc_nil R N) (W.map i)
      (i x) (i z) (i a) (i b) s he hb hs)

end Q484.Crystal

