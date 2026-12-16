import Q484.Crystal.TraceTransportInfinityAtlas
import Q484.Crystal.TraceTransportPairBase
import Q484.Crystal.PDInfinityRing

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']

theorem trace_infinity_image (W : WeierstrassCurve.Affine R) (g : pdInfinityRing W →ₐ[R] A) :
    pdInfinityEq W (g (AdjoinRoot.of (pdInfinityPolynomial W) X))
      (g (AdjoinRoot.root (pdInfinityPolynomial W))) = 0 := by
  simpa only [pdInfX,pdInfZ,Algebra.algebraMap_self_apply,pdInfinityEq,map_sub,map_mul,
    map_add,map_pow,map_zero,AlgHom.commutes] using congrArg g (pdInfEquation W (pdInfinityRing W))

variable (N : ℕ)
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "T'" => AdjoinRoot (X^N : A'[X])
local notation "ι" => algebraMap A T
local notation "ι'" => algebraMap A' T'

theorem trace_infinity_path_unique (W : WeierstrassCurve.Affine R)
    (x z a b : A) (base : pdInfinityEq W x z = 0)
    (bez : a*pdInfinityFx W x z+b*pdInfinityFz W x z = 1) :
    ∃! p : T × T, p.1 ∈ Ideal.span {AdjoinRoot.root (X^N : A[X])} ∧
      p.2 ∈ Ideal.span {AdjoinRoot.root (X^N : A[X])} ∧
      pdInfinityEq W (ι x+p.1) (ι z+p.2) = 0 ∧
      ι b*p.1-ι a*p.2 = AdjoinRoot.root (X^N : A[X]) := by
  let V := W.map (algebraMap R A)
  have he : pdInfinityEq V x z = 0 := by
    simpa only [V,pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using base
  have hb : a*pdInfinityFx V x z+b*pdInfinityFz V x z = 1 := by
    simpa only [V,pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using bez
  simpa only [V,pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
    Algebra.algebraMap_self_apply,← IsScalarTower.algebraMap_apply R A T] using
    trace_transport_trunc_plane_inf N V x z a b he hb

set_option maxHeartbeats 1000000 in
theorem trace_infinity_path_base (W : WeierstrassCurve.Affine R)
    (f : A →ₐ[R] A') (x z a b : A)
    (base : pdInfinityEq W (f x) (f z) = 0)
    (bez : f a*pdInfinityFx W (f x) (f z)+f b*pdInfinityFz W (f x) (f z) = 1)
    (g : pdInfinityRing W →ₐ[R] T) (g' : pdInfinityRing W →ₐ[R] T') :
    let X₀ := AdjoinRoot.of (pdInfinityPolynomial W) X
    let Z₀ := AdjoinRoot.root (pdInfinityPolynomial W)
    let s := AdjoinRoot.root (X^N : A[X])
    let s' := AdjoinRoot.root (X^N : A'[X])
    (g X₀-ι x ∈ Ideal.span {s} ∧ g Z₀-ι z ∈ Ideal.span {s}) →
    ι b*(g X₀-ι x)-ι a*(g Z₀-ι z) = s →
    (g' X₀-ι' (f x) ∈ Ideal.span {s'} ∧ g' Z₀-ι' (f z) ∈ Ideal.span {s'}) →
    ι' (f b)*(g' X₀-ι' (f x))-ι' (f a)*(g' Z₀-ι' (f z)) = s' →
    (traceTruncBase N f).comp g = g' := by
  intro X₀ Z₀ s s' hm ht hm' ht'
  have add (u v : T) : u+(v-u) = v := by ring
  have add' (u v : T') : u+(v-u) = v := by ring
  have eq := trace_transport_pair_base N f x z a b
    (fun u v => pdInfinityEq W u v = 0) (fun u v => pdInfinityEq W u v = 0)
    (fun u v he => by
      simpa only [pdInfinityEq,map_add,map_mul,map_sub,map_pow,map_zero,AlgHom.commutes] using
        congrArg (traceTruncBase N f) he)
    (g X₀-ι x,g Z₀-ι z) (g' X₀-ι' (f x),g' Z₀-ι' (f z))
    ⟨hm.1,hm.2,by simpa only [add,X₀,Z₀] using trace_infinity_image W g,ht⟩
    ⟨hm'.1,hm'.2,by simpa only [add',X₀,Z₀] using trace_infinity_image W g',ht'⟩
    (trace_infinity_path_unique N W (f x) (f z) (f a) (f b) base bez)
  simp only [add,add'] at eq
  exact trace_infinity_ext W _ _ eq.1 eq.2

end Q484.Crystal
