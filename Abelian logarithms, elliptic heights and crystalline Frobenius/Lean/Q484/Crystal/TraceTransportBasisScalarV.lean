import Q484.Crystal.TraceTransportScalarSpec
import Q484.Crystal.TraceTransportScalarDifferential
import Q484.Crystal.TraceTransportInfinitySmooth
import Q484.Crystal.TraceTransportFrobBasis

namespace Q484.Crystal
open KaehlerDifferential WeierstrassCurve
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {W : WeierstrassCurve.Affine R}
set_option maxHeartbeats 3000000

private theorem cancel_v {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {a b : A} (cop : IsCoprime a b) {w v : M}
    (h : a • w = a • v) (g : (-b) • w = (-b) • v) : w = v := by
  obtain ⟨r,s,e⟩ := cop
  rw [neg_smul,neg_smul,neg_inj] at g
  calc
    w = (r*a+s*b) • w := by rw [e,one_smul]
    _ = (r*a+s*b) • v := by simp only [add_smul,mul_smul,h,g]
    _ = v := by rw [e,one_smul]

local notation "W₁" => W.map (algebraMap R S)
local notation "V₁" => pdInfinityRing W₁

theorem trace_basis_scalar_v [W.IsElliptic] (f : TraceCurveScalar W S)
    (v : KaehlerDifferential R (pdInfinityRing W)) (v' : KaehlerDifferential S V₁)
    (dt : D R _ (traceFrobT W) = (-pdInfinityFz W (traceFrobT W) (traceFrobZ W)) • v)
    (dz : D R _ (traceFrobZ W) = pdInfinityFx W (traceFrobT W) (traceFrobZ W) • v)
    (dt' : D S _ (traceFrobT W₁) = (-pdInfinityFz W₁ (traceFrobT W₁) (traceFrobZ W₁)) • v')
    (dz' : D S _ (traceFrobZ W₁) = pdInfinityFx W₁ (traceFrobT W₁) (traceFrobZ W₁) • v') :
    traceScalarDifferentialOfMap S f.infinity v = v' := by
  have cop : IsCoprime (pdInfinityFx W₁ (traceFrobT W₁) (traceFrobZ W₁))
      (pdInfinityFz W₁ (traceFrobT W₁) (traceFrobZ W₁)) := by
    simpa only [pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using trace_transport_inf_smooth
        ((W₁).map (algebraMap S V₁)) _ _ (trace_transport_frob_basis_infinity W₁)
  have et := congrArg (traceScalarDifferentialOfMap S f.infinity) dt
  have ez := congrArg (traceScalarDifferentialOfMap S f.infinity) dz
  rw [traceScalarDifferentialOfMap_D,f.t,dt',traceScalarDifferentialOfMap_smul] at et
  rw [traceScalarDifferentialOfMap_D,f.z,dz',traceScalarDifferentialOfMap_smul] at ez
  apply cancel_v cop
  · simpa only [pdInfinityFx,Affine.map,map_a₁,map_a₂,map_a₄,map_sub,map_mul,map_pow,
      map_ofNat,AlgHom.commutes,← IsScalarTower.algebraMap_apply R S V₁,f.t,f.z] using ez.symm
  · simpa only [pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_neg,
      map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply R S V₁,f.t,f.z] using et.symm

end Q484.Crystal
