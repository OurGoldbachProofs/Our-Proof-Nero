import Q484.Crystal.TraceTransportScalarSpec
import Q484.Crystal.TraceTransportScalarDifferential
import Q484.Crystal.KahlerSmooth

namespace Q484.Crystal
open KaehlerDifferential WeierstrassCurve
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {W : WeierstrassCurve.Affine R}
set_option maxHeartbeats 3200000

private theorem trace_basis_scalar_cancel {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {a b : A} (cop : IsCoprime a b) {w v : M}
    (h : b • w = b • v) (g : (-a) • w = (-a) • v) : w = v := by
  obtain ⟨r,s,e⟩ := cop
  rw [neg_smul,neg_smul,neg_inj] at g
  calc
    w = (r*a+s*b) • w := by rw [e,one_smul]
    _ = (r*a+s*b) • v := by rw [add_smul,add_smul,mul_smul,mul_smul,g,h,mul_smul,mul_smul]
    _ = v := by rw [e,one_smul]

local notation "W₁" => W.map (algebraMap R S)
local notation "i₀" => algebraMap R W.CoordinateRing
local notation "i₁" => algebraMap S (WeierstrassCurve.Affine.CoordinateRing W₁)

theorem trace_basis_scalar_u [W.IsElliptic] (f : TraceCurveScalar W S)
    (ω : KaehlerDifferential R W.CoordinateRing)
    (ω' : KaehlerDifferential S (W₁).CoordinateRing)
    (dx : D R _ (traceFrobX W) =
      (2*traceFrobY W + i₀ W.a₁*traceFrobX W + i₀ W.a₃) • ω)
    (dy : D R _ (traceFrobY W) =
      (3*traceFrobX W^2 + 2*i₀ W.a₂*traceFrobX W + i₀ W.a₄ - i₀ W.a₁*traceFrobY W) • ω)
    (dx' : D S _ (traceFrobX W₁) =
      (2*traceFrobY W₁ + i₁ (W₁).a₁*traceFrobX W₁ + i₁ (W₁).a₃) • ω')
    (dy' : D S _ (traceFrobY W₁) =
      (3*traceFrobX W₁^2 + 2*i₁ (W₁).a₂*traceFrobX W₁ + i₁ (W₁).a₄ -
        i₁ (W₁).a₁*traceFrobY W₁) • ω') :
    traceScalarDifferentialOfMap S f.affine ω = ω' := by
  have hc (a : R) : f.affine (i₀ a) = i₁ (algebraMap R S a) :=
    (f.affine.commutes a).trans (IsScalarTower.algebraMap_apply R S _ a)
  have ex := congrArg (traceScalarDifferentialOfMap S f.affine) dx
  have ey := congrArg (traceScalarDifferentialOfMap S f.affine) dy
  rw [traceScalarDifferentialOfMap_D,f.x,dx',traceScalarDifferentialOfMap_smul] at ex
  rw [traceScalarDifferentialOfMap_D,f.y,dy',traceScalarDifferentialOfMap_smul] at ey
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hc,f.x,f.y] at ex ey
  apply trace_basis_scalar_cancel (smooth_partials_coprime _ (trace_transport_frob_basis_affine W₁))
  · exact ex.symm
  · rw [neg_sub]
    exact ey.symm

end Q484.Crystal

