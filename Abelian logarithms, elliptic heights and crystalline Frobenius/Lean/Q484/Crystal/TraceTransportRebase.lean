import Q484.Crystal.TraceTransportTruncPairNil
import Q484.Crystal.TraceTransportPDShift

namespace Q484.Crystal
open Polynomial WeierstrassCurve

variable {R : Type*} [CommRing R] (N : ℕ) {I : Ideal R}

theorem trace_transport_rebase_pow (h : DividedPowers I)
    (hN : (N : AdjoinRoot (X^N : R[X])) = 0)
    (x y u v a b : R) (hx : x-u ∈ I) (hy : y-v ∈ I)
    (p : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X]))
    (hp : p.1 ∈ Ideal.span {AdjoinRoot.root (X^N : R[X])})
    (hp' : p.2 ∈ Ideal.span {AdjoinRoot.root (X^N : R[X])}) :
    let i := algebraMap R (AdjoinRoot (X^N : R[X]))
    (i x+p.1-i u)^N = 0 ∧ (i y+p.2-i v)^N = 0 ∧
      (i b*(i x+p.1-i u)-i a*(i y+p.2-i v))^N = 0 := by
  intro i
  have shift (z : AdjoinRoot (X^N : R[X]))
      (hz : z ∈ Ideal.span {AdjoinRoot.root (X^N : R[X])}) (c : R) (hc : c ∈ I) :
      (z+i c)^N = 0 :=
    (trace_transport_pd_shift_map h c hc i N hN z).trans (trace_trunc_pow_of_mem N z hz)
  have ex : i x+p.1-i u = p.1+i (x-u) := by rw [map_sub]; ring
  have ey : i y+p.2-i v = p.2+i (y-v) := by rw [map_sub]; ring
  rw [ex,ey]
  refine ⟨shift _ hp _ hx,shift _ hp' _ hy,?_⟩
  let J := Ideal.span {AdjoinRoot.root (X^N : R[X])}
  have hz := J.sub_mem (J.mul_mem_left (i b) hp) (J.mul_mem_left (i a) hp')
  have hc := I.sub_mem (I.mul_mem_left b hx) (I.mul_mem_left a hy)
  rw [show i b*(p.1+i (x-u))-i a*(p.2+i (y-v)) =
    i b*p.1-i a*p.2+i (b*(x-u)-a*(y-v)) by simp only [map_sub,map_mul]; ring]
  exact shift _ hz _ hc

set_option maxHeartbeats 800000 in
theorem trace_transport_rebase (h : DividedPowers I)
    (hN : (N : AdjoinRoot (X^N : R[X])) = 0)
    (W : WeierstrassCurve.Affine R) (x y u v a b : R) (hx : x-u ∈ I) (hy : y-v ∈ I)
    (base : W.Equation u v)
    (bez : a*(W.a₁*v-(3*u^2+2*W.a₂*u+W.a₄))+b*(2*v+W.a₁*u+W.a₃) = 1)
    (p q : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X])) :
    let i := algebraMap R (AdjoinRoot (X^N : R[X]))
    let s := AdjoinRoot.root (X^N : R[X])
    let t := i b*(i x+p.1-i u)-i a*(i y+p.2-i v)
    (p.1 ∈ Ideal.span {s} ∧ p.2 ∈ Ideal.span {s} ∧ (W.map i).Equation (i x+p.1) (i y+p.2)) →
    (q.1 ∈ Ideal.span {s} ∧ q.2 ∈ Ideal.span {s} ∧ (W.map i).Equation (i u+q.1) (i v+q.2) ∧
      i b*q.1-i a*q.2 = s) →
    ∃ ht : t^N = 0, i u+traceTruncSubst N t ht q.1 = i x+p.1 ∧
      i v+traceTruncSubst N t ht q.2 = i y+p.2 := by
  intro i s t hp hq
  obtain ⟨ex,ey,ht⟩ := trace_transport_rebase_pow N h hN x y u v a b hx hy p hp.1 hp.2.1
  have hm : t ∈ nilradical _ := mem_nilradical.mpr ⟨N,ht⟩
  have nil : ∀ z ∈ nilradical (AdjoinRoot (X^N : R[X])), IsNilpotent z :=
    fun _ hz => mem_nilradical.mp hz
  have hb := congrArg i bez
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] at hb
  have he := base.map i
  have unique := trace_transport_plane_pair _ _ _ (i a) (i b) t (i u) (i v)
    (W.map i).Equation hb hm
    (trace_transport_plane _ nil (W.map i) (i u) (i v) (i a) (i b) t he hb hm)
  have eq := trace_transport_trunc_pair_nil N W u v a b t ht q (i x+p.1-i u,i y+p.2-i v)
    hq ⟨mem_nilradical.mpr ⟨N,ex⟩,mem_nilradical.mpr ⟨N,ey⟩,by
      simpa only [i,show ∀ r s : AdjoinRoot (X^N : R[X]), r+(s-r) = s by intros; ring] using hp.2.2,rfl⟩ unique
  refine ⟨ht,?_,?_⟩
  · have e : traceTruncSubst N t ht q.1 = i x+p.1-i u := congrArg Prod.fst eq
    rw [e]; ring
  · have e : traceTruncSubst N t ht q.2 = i y+p.2-i v := congrArg Prod.snd eq
    rw [e]; ring

set_option maxHeartbeats 800000 in
theorem trace_transport_rebase_inf (h : DividedPowers I)
    (hN : (N : AdjoinRoot (X^N : R[X])) = 0)
    (W : WeierstrassCurve.Affine R) (x y u v a b : R) (hx : x-u ∈ I) (hy : y-v ∈ I)
    (base : pdInfinityEq W u v = 0)
    (bez : a*pdInfinityFx W u v+b*pdInfinityFz W u v = 1)
    (p q : AdjoinRoot (X^N : R[X]) × AdjoinRoot (X^N : R[X])) :
    let i := algebraMap R (AdjoinRoot (X^N : R[X]))
    let s := AdjoinRoot.root (X^N : R[X])
    let t := i b*(i x+p.1-i u)-i a*(i y+p.2-i v)
    (p.1 ∈ Ideal.span {s} ∧ p.2 ∈ Ideal.span {s} ∧ pdInfinityEq (W.map i) (i x+p.1) (i y+p.2) = 0) →
    (q.1 ∈ Ideal.span {s} ∧ q.2 ∈ Ideal.span {s} ∧ pdInfinityEq (W.map i) (i u+q.1) (i v+q.2) = 0 ∧
      i b*q.1-i a*q.2 = s) →
    ∃ ht : t^N = 0, i u+traceTruncSubst N t ht q.1 = i x+p.1 ∧
      i v+traceTruncSubst N t ht q.2 = i y+p.2 := by
  intro i s t hp hq
  obtain ⟨ex,ey,ht⟩ := trace_transport_rebase_pow N h hN x y u v a b hx hy p hp.1 hp.2.1
  have hm : t ∈ nilradical _ := mem_nilradical.mpr ⟨N,ht⟩
  have nil : ∀ z ∈ nilradical (AdjoinRoot (X^N : R[X])), IsNilpotent z :=
    fun _ hz => mem_nilradical.mp hz
  have he : pdInfinityEq (W.map i) (i u) (i v) = 0 := by
    simpa only [pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply,map_add,map_sub,map_mul,map_pow,map_zero] using congrArg i base
  have hb : i a*pdInfinityFx (W.map i) (i u) (i v)+i b*pdInfinityFz (W.map i) (i u) (i v) = 1 := by
    simpa only [pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using
      congrArg i bez
  have unique := trace_transport_plane_pair _ _ _ (i a) (i b) t (i u) (i v)
    (fun w z => pdInfinityEq (W.map i) w z = 0) hb hm
    (trace_transport_plane_inf _ nil (W.map i) (i u) (i v) (i a) (i b) t he hb hm)
  have eq := trace_transport_trunc_pair_inf_nil N W u v a b t ht q (i x+p.1-i u,i y+p.2-i v)
    hq ⟨mem_nilradical.mpr ⟨N,ex⟩,mem_nilradical.mpr ⟨N,ey⟩,by
      simpa only [i,show ∀ r s : AdjoinRoot (X^N : R[X]), r+(s-r) = s by intros; ring] using hp.2.2,rfl⟩ unique
  refine ⟨ht,?_,?_⟩
  · have e : traceTruncSubst N t ht q.1 = i x+p.1-i u := congrArg Prod.fst eq
    rw [e]; ring
  · have e : traceTruncSubst N t ht q.2 = i y+p.2-i v := congrArg Prod.snd eq
    rw [e]; ring

end Q484.Crystal


