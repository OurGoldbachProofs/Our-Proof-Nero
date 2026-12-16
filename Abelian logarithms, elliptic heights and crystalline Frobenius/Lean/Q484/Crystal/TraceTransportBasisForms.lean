import Q484.Crystal.TraceTransportPlaneDeriv

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 1000000

theorem trace_plane_basis_forms (H : R[X][X])
    (cop : IsCoprime (AdjoinRoot.mk H (tracePlaneDx H)) (AdjoinRoot.mk H (tracePlaneDy H))) :
    ∃ ω : Ω[AdjoinRoot H⁄R], ∃ d : Derivation R (AdjoinRoot H) (AdjoinRoot H),
      D R _ (AdjoinRoot.of H X) = AdjoinRoot.mk H (tracePlaneDy H) • ω ∧
      D R _ (AdjoinRoot.root H) = (-AdjoinRoot.mk H (tracePlaneDx H)) • ω ∧
      d.liftKaehlerDifferential ω = 1 ∧ Function.Bijective d.liftKaehlerDifferential := by
  have he := (trace_plane_d_mk H H).symm
  rw [AdjoinRoot.mk_self,map_zero] at he
  obtain ⟨ω,hx,hy⟩ := cyclic_relation cop _ _ he
  obtain ⟨d,hd⟩ := trace_plane_deriv H
  have dx : d (AdjoinRoot.of H X) = AdjoinRoot.mk H (tracePlaneDy H) := by
    change d (AdjoinRoot.mk H (C X)) = _
    rw [hd,trace_plane_jac_apply,trace_plane_dx_C,derivative_X,map_one,
      show tracePlaneDy (C (X : R[X])) = 0 from derivative_C,mul_one,mul_zero,sub_zero]
  have dy : d (AdjoinRoot.root H) = -AdjoinRoot.mk H (tracePlaneDx H) := by
    change d (AdjoinRoot.mk H X) = _
    rw [hd,trace_plane_jac_apply,trace_plane_dx_X,
      show tracePlaneDy (X : R[X][X]) = 1 from derivative_X,mul_zero,mul_one,zero_sub,map_neg]
  have eω : d.liftKaehlerDifferential ω = 1 := by
    have ex := congrArg d.liftKaehlerDifferential hx
    have ey := congrArg d.liftKaehlerDifferential hy
    rw [map_smul,smul_eq_mul,d.liftKaehlerDifferential_comp_D,dx] at ex
    rw [map_smul,smul_eq_mul,d.liftKaehlerDifferential_comp_D,dy] at ey
    obtain ⟨u,v,h⟩ := cop
    calc
      _ = (u * AdjoinRoot.mk H (tracePlaneDx H) + v * AdjoinRoot.mk H (tracePlaneDy H)) *
          d.liftKaehlerDifferential ω := by rw [h,one_mul]
      _ = u * AdjoinRoot.mk H (tracePlaneDx H) + v * AdjoinRoot.mk H (tracePlaneDy H) := by
        linear_combination v * ex - u * ey
      _ = 1 := h
  have g (z : AdjoinRoot H) : d z • ω = D R _ z := by
    induction z using AdjoinRoot.induction_on with
    | ih P =>
      rw [hd,trace_plane_jac_apply,map_sub,map_mul,map_mul,trace_plane_d_mk,← hx,← hy]
      module
  have inv (w : Ω[AdjoinRoot H⁄R]) : d.liftKaehlerDifferential w • ω = w := by
    have hw : w ∈ Submodule.span (AdjoinRoot H) (Set.range (D R (AdjoinRoot H))) := by
      rw [span_range_derivation]
      trivial
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨q,rfl⟩ := hz
      rw [d.liftKaehlerDifferential_comp_D,g]
    | zero => simp
    | add x y _ _ ih jh => rw [map_add,add_smul,ih,jh]
    | smul a x _ ih => rw [map_smul,smul_eq_mul,mul_smul,ih]
  refine ⟨ω,d,hx.symm,hy.symm,eω,?_,fun c => ⟨c • ω,?_⟩⟩
  · intro x y eq
    exact (inv x).symm.trans ((congrArg (fun c : AdjoinRoot H => c • ω) eq).trans (inv y))
  · rw [map_smul,eω,smul_eq_mul,mul_one]

end Q484.Crystal
