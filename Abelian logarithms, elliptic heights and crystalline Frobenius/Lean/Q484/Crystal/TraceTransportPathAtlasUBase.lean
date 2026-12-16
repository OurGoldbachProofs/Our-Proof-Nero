import Q484.Crystal.TraceTransportPairBase
import Q484.Crystal.TraceTransportPathAtlasU

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] {I : Ideal A} {I' : Ideal A'}
    {N : ℕ} {J J' : Type*}
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "T'" => AdjoinRoot (X^N : A'[X])
local notation "ι" => algebraMap A T
local notation "ι'" => algebraMap A' T'
local notation "S" => AdjoinRoot.root (X^N : A[X])
local notation "S'" => AdjoinRoot.root (X^N : A'[X])

theorem trace_transport_u_map (W : WeierstrassCurve.Affine R) (f : A →ₐ[R] A')
    (x y : A) (base : (W.map (algebraMap R A)).Equation x y) :
    (W.map (algebraMap R A')).Equation (f x) (f y) := by
  rw [Affine.equation_iff] at base ⊢
  simpa only [Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_add,map_mul,map_pow,
    AlgHom.commutes] using congrArg f base

theorem trace_transport_u_bez_map (W : WeierstrassCurve.Affine R) (f : A →ₐ[R] A')
    (x y a b : A) (bez : let V := W.map (algebraMap R A)
      a*(V.a₁*y-(3*x^2+2*V.a₂*x+V.a₄))+b*(2*y+V.a₁*x+V.a₃) = 1) :
    let V := W.map (algebraMap R A')
    f a*(V.a₁*f y-(3*(f x)^2+2*V.a₂*f x+V.a₄))+f b*(2*f y+V.a₁*f x+V.a₃) = 1 := by
  simpa only [Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_add,map_sub,map_mul,map_pow,
    map_ofNat,map_one,AlgHom.commutes] using congrArg f bez

set_option maxHeartbeats 1500000 in
theorem trace_transport_path_atlas_u_base (W : WeierstrassCurve.Affine R)
    (P : TracePathAtlas R A W.CoordinateRing I N J)
    (Q : TracePathAtlas R A' W.CoordinateRing I' N J')
    (f : A →ₐ[R] A') (l : J → J') (x y a b : J → A)
    (base : ∀ i, (W.map (algebraMap R A)).Equation (x i) (y i))
    (bez : ∀ i, let V := W.map (algebraMap R A)
      a i*(V.a₁*y i-(3*(x i)^2+2*V.a₂*x i+V.a₄))+b i*(2*y i+V.a₁*x i+V.a₃) = 1)
    (hp : ∀ i, ∃ p : T × T, p.1 ∈ Ideal.span {S} ∧ p.2 ∈ Ideal.span {S} ∧
        P.path i (AdjoinRoot.of W.polynomial X) = ι (x i)+p.1 ∧
        P.path i (AdjoinRoot.root W.polynomial) = ι (y i)+p.2 ∧
        ((W.map (algebraMap R A)).map ι).Equation (ι (x i)+p.1) (ι (y i)+p.2) ∧
        ι (b i)*p.1-ι (a i)*p.2 = S)
    (hq : ∀ i, ∃ q : T' × T', q.1 ∈ Ideal.span {S'} ∧ q.2 ∈ Ideal.span {S'} ∧
        Q.path (l i) (AdjoinRoot.of W.polynomial X) = ι' (f (x i))+q.1 ∧
        Q.path (l i) (AdjoinRoot.root W.polynomial) = ι' (f (y i))+q.2 ∧
        ((W.map (algebraMap R A')).map ι').Equation (ι' (f (x i))+q.1) (ι' (f (y i))+q.2) ∧
        ι' (f (b i))*q.1-ι' (f (a i))*q.2 = S') :
    ∀ i, (traceTruncBase N f).comp (P.path i) = Q.path (l i) := by
  intro i
  obtain ⟨p,pm,pn,px,py,pe⟩ := hp i
  obtain ⟨q,qm,qn,qx,qy,qe⟩ := hq i
  have uniq := trace_transport_trunc_plane N (W.map (algebraMap R A'))
    _ _ _ _ (trace_transport_u_map W f _ _ (base i))
    (trace_transport_u_bez_map W f _ _ _ _ (bez i))
  have hmap (v w : T) (e : ((W.map (algebraMap R A)).map ι).Equation v w) :
      ((W.map (algebraMap R A')).map ι').Equation (traceTruncBase N f v) (traceTruncBase N f w) := by
    rw [Affine.equation_iff] at e ⊢
    simpa only [Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_add,map_mul,map_pow,
      trace_trunc_base_c,AlgHom.commutes] using congrArg (traceTruncBase N f) e
  obtain ⟨ex,ey⟩ := trace_transport_pair_base N f (x i) (y i) (a i) (b i)
    ((W.map (algebraMap R A)).map ι).Equation ((W.map (algebraMap R A')).map ι').Equation
    hmap p q ⟨pm,pn,pe⟩ ⟨qm,qn,qe⟩ uniq
  apply trace_transport_u_ext W
  · rw [AlgHom.comp_apply,px,qx,ex]
  · rw [AlgHom.comp_apply,py,qy,ey]

end Q484.Crystal
