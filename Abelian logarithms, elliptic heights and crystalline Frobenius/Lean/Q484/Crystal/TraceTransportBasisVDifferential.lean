import Q484.Crystal.TraceTransportBasisForms
import Q484.Crystal.TraceTransportFrobBasis
import Q484.Crystal.TraceTransportInfinitySmooth

namespace Q484.Crystal
open Polynomial KaehlerDifferential WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
set_option maxHeartbeats 1800000

private theorem mk_const (a : R) : AdjoinRoot.mk (pdInfinityPolynomial W) (C (C a)) =
    algebraMap R (pdInfinityRing W) a := rfl

private theorem mk_var : AdjoinRoot.mk (pdInfinityPolynomial W) (C X) = traceFrobT W := rfl

private theorem mk_root : AdjoinRoot.mk (pdInfinityPolynomial W) X = traceFrobZ W := rfl

theorem trace_basis_v_dx :
    AdjoinRoot.mk (pdInfinityPolynomial W) (tracePlaneDx (pdInfinityPolynomial W)) =
    pdInfinityFx W (traceFrobT W) (traceFrobZ W) := by
  conv_lhs => arg 2; unfold pdInfinityPolynomial
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,trace_plane_dx_C,
    trace_plane_dx_X,derivative_mul,derivative_C,derivative_X,derivative_one,Derivation.map_one_eq_zero,pow_succ,pow_zero,
    map_mul,map_one,map_zero,mk_const,mk_var,mk_root,pdInfinityFx]
  ring

theorem trace_basis_v_dz :
    AdjoinRoot.mk (pdInfinityPolynomial W) (tracePlaneDy (pdInfinityPolynomial W)) =
    pdInfinityFz W (traceFrobT W) (traceFrobZ W) := by
  conv_lhs => arg 2; unfold pdInfinityPolynomial
  simp only [trace_plane_dy_apply,map_add,map_sub,derivative_mul,derivative_C,derivative_X,derivative_one,Derivation.map_one_eq_zero,
    pow_succ,pow_zero,map_mul,map_one,map_zero,mk_const,mk_var,mk_root,pdInfinityFz]
  ring

theorem trace_basis_v_differential [W.IsElliptic] :
    ∃ ω : KaehlerDifferential R (pdInfinityRing W),
      D R _ (traceFrobT W) = (-pdInfinityFz W (traceFrobT W) (traceFrobZ W)) • ω ∧
      D R _ (traceFrobZ W) = pdInfinityFx W (traceFrobT W) (traceFrobZ W) • ω ∧
      Function.Bijective fun x : pdInfinityRing W => x • ω := by
  have cop : IsCoprime (pdInfinityFx W (traceFrobT W) (traceFrobZ W))
      (pdInfinityFz W (traceFrobT W) (traceFrobZ W)) := by
    simpa only [pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using trace_transport_inf_smooth
        (W.map (algebraMap R (pdInfinityRing W))) _ _ (trace_transport_frob_basis_infinity W)
  rw [← trace_basis_v_dx,← trace_basis_v_dz] at cop
  obtain ⟨ω,d,ht,hz,hd,bij⟩ := trace_plane_basis_forms (pdInfinityPolynomial W) cop
  rw [trace_basis_v_dz] at ht
  rw [trace_basis_v_dx] at hz
  refine ⟨-ω,?_,?_,?_,?_⟩
  · rw [neg_smul,smul_neg,neg_neg]
    exact ht
  · rw [neg_smul] at hz
    rw [smul_neg]
    exact hz
  · intro x y h
    have e := congrArg d.liftKaehlerDifferential h
    simpa only [map_smul,map_neg,hd,smul_eq_mul,mul_neg,mul_one,neg_inj] using e
  · intro η
    refine ⟨-d.liftKaehlerDifferential η,bij.1 ?_⟩
    rw [map_smul,map_neg,hd,smul_eq_mul,neg_mul_neg,mul_one]

end Q484.Crystal



