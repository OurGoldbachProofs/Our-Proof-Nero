import Q484.Crystal.TraceTransportOpen
import Q484.Crystal.TraceTransportRebase

namespace Q484.Crystal
open Polynomial
variable {A : Type*} [CommRing A] (N : ℕ) {I : Ideal A}
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "ι" => algebraMap A T
local notation "s₀" => AdjoinRoot.root (X^N : A[X])
local notation "J" => Ideal.span {s₀}

theorem trace_transport_open_trunc (W : WeierstrassCurve.Affine A)
    (x y z : A) (h : y*z = 1) (u v : T) (hu : u ∈ J) (hv : v ∈ J)
    (he : (W.map ι).Equation (ι x+u) (ι y+v)) :
    ∃ Z : T, (ι y+v)*Z = 1 ∧ (ι x+u)*Z-ι (x*z) ∈ J ∧ Z-ι z ∈ J ∧
      pdInfinityEq (W.map ι) ((ι x+u)*Z) Z = 0 := by
  let f := Ideal.Quotient.mk J
  have nil : ∀ r ∈ J, IsNilpotent r := fun r hr => ⟨N,trace_trunc_pow_of_mem N r hr⟩
  have hr : f (ι y+v)*f (ι z) = 1 := by
    rw [map_add,show f v = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv,
      add_zero,← map_mul,← map_mul,h,map_one,map_one]
  obtain ⟨Z,hZ,hz⟩ := trace_transport_open_lift J nil _ _ hr
  refine ⟨Z,hZ,?_,?_,(trace_transport_open_iff _ _ _ _ hZ).mp he⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_mul,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hu,
      add_zero,hz,map_mul ι,map_mul,sub_self]
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,hz,sub_self]

set_option maxHeartbeats 1200000 in
theorem trace_transport_open_param (h : DividedPowers I) (hN : (N : T) = 0)
    (W : WeierstrassCurve.Affine A) (x y z a b : A) (hy : y*z = 1)
    (base : W.Equation x y)
    (bez : a*pdInfinityFx W (x*z) z+b*pdInfinityFz W (x*z) z = 1)
    (u v : T) (hu : u ∈ J) (hv : v ∈ J)
    (he : (W.map ι).Equation (ι x+u) (ι y+v))
    (q : T × T) (hq : q.1 ∈ J ∧ q.2 ∈ J ∧
      pdInfinityEq (W.map ι) (ι (x*z)+q.1) (ι z+q.2) = 0 ∧ ι b*q.1-ι a*q.2 = s₀) :
    ∃ (Z : T) (σ : T →ₐ[A] T), (ι y+v)*Z = 1 ∧
      σ s₀ = ι b*((ι x+u)*Z-ι (x*z))-ι a*(Z-ι z) ∧
      ι (x*z)+σ q.1 = (ι x+u)*Z ∧ ι z+σ q.2 = Z := by
  obtain ⟨Z,hZ,ht,hz,eq⟩ := trace_transport_open_trunc N W x y z hy u v hu hv he
  let p : T × T := ((ι x+u)*Z-ι (x*z),Z-ι z)
  have ex : ι (x*z)+p.1 = (ι x+u)*Z := by dsimp [p]; ring
  have ez : ι z+p.2 = Z := by dsimp [p]; ring
  obtain ⟨ht',e₁,e₂⟩ := trace_transport_rebase_inf N h hN W (x*z) z (x*z) z a b
    (by rw [sub_self]; exact I.zero_mem) (by rw [sub_self]; exact I.zero_mem)
    ((trace_transport_open_iff W x y z hy).mp base) bez p q
    ⟨ht,hz,by rw [ex,ez]; exact eq⟩ hq
  refine ⟨Z,traceTruncSubst N _ ht',hZ,?_,e₁.trans ex,e₂.trans ez⟩
  rw [trace_trunc_subst_root,ex,ez]

end Q484.Crystal
