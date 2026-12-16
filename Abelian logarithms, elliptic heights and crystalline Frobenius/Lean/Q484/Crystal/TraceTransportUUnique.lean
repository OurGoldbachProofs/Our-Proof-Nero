import Q484.Crystal.TraceTransportPathAtlasUBase

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (W : WeierstrassCurve.Affine R)

theorem trace_transport_u_equation (i : W.CoordinateRing →ₐ[R] A) :
    (W.map (algebraMap R A)).Equation (i (AdjoinRoot.of W.polynomial X))
      (i (AdjoinRoot.root W.polynomial)) := by
  let x := i (AdjoinRoot.of W.polynomial X)
  let y := i (AdjoinRoot.root W.polynomial)
  have eq : i.comp (AdjoinRoot.ofAlgHom R W.polynomial) = aeval x :=
    Polynomial.algHom_ext (aeval_X _).symm
  have he := congrArg i.toRingHom (AdjoinRoot.eval₂_root W.polynomial)
  rw [hom_eval₂,map_zero] at he
  change W.polynomial.eval₂ (i.comp (AdjoinRoot.ofAlgHom R W.polynomial)).toRingHom y = 0 at he
  rw [eq] at he
  simp only [Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C] at he
  change y^2 + aeval x (C W.a₁ * X + C W.a₃) * y -
    aeval x (X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆) = 0 at he
  simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,add_mul,← add_assoc] at he
  rw [Affine.equation_iff']
  exact he

variable {N : ℕ}
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "ι" => algebraMap A T
local notation "S" => AdjoinRoot.root (X^N : A[X])
local notation "xx" => AdjoinRoot.of W.polynomial X
local notation "yy" => AdjoinRoot.root W.polynomial

set_option maxHeartbeats 1200000 in
theorem trace_transport_u_unique (x y a b : A)
    (base : (W.map (algebraMap R A)).Equation x y)
    (bez : let V := W.map (algebraMap R A)
      a*(V.a₁*y-(3*x^2+2*V.a₂*x+V.a₄))+b*(2*y+V.a₁*x+V.a₃) = 1)
    (t : T) (ht : t ∈ Ideal.span {S}) (P Q : W.CoordinateRing →ₐ[R] T)
    (hP : P xx - ι x ∈ Ideal.span {S} ∧ P yy - ι y ∈ Ideal.span {S} ∧
      ι b*(P xx - ι x)-ι a*(P yy - ι y) = t)
    (hQ : Q xx - ι x ∈ Ideal.span {S} ∧ Q yy - ι y ∈ Ideal.span {S} ∧
      ι b*(Q xx - ι x)-ι a*(Q yy - ι y) = t) : P = Q := by
  let V := W.map (algebraMap R A)
  have hb := congrArg ι bez
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] at hb
  have uniq := trace_transport_plane_pair _ _ _ (ι a) (ι b) t (ι x) (ι y)
    (V.map ι).Equation hb ht (trace_transport_plane _ (trace_transport_trunc_nil A N)
      (V.map ι) (ι x) (ι y) (ι a) (ι b) t (base.map ι) hb ht)
  have eq (f : W.CoordinateRing →ₐ[R] T) :
      (V.map ι).Equation (ι x+(f xx-ι x)) (ι y+(f yy-ι y)) := by
    rw [show ι x+(f xx-ι x) = f xx by abel,show ι y+(f yy-ι y) = f yy by abel]
    simpa only [V,Affine.equation_iff,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      ← IsScalarTower.algebraMap_apply R A T] using trace_transport_u_equation W f
  have e : (P xx-ι x,P yy-ι y) = (Q xx-ι x,Q yy-ι y) :=
    uniq.unique ⟨hP.1,hP.2.1,eq P,hP.2.2⟩ ⟨hQ.1,hQ.2.1,eq Q,hQ.2.2⟩
  exact trace_transport_u_ext W P Q (sub_left_inj.mp (congrArg Prod.fst e))
    (sub_left_inj.mp (congrArg Prod.snd e))

end Q484.Crystal

