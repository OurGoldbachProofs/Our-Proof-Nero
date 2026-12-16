import Q484.Crystal.TraceTransportBasisForms
import Q484.Crystal.TraceTransportUUnique
import Q484.Crystal.KahlerSmooth

namespace Q484.Crystal
open Polynomial WeierstrassCurve KaehlerDifferential
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
set_option maxHeartbeats 1500000
local notation "x₀" => AdjoinRoot.of W.polynomial X
local notation "y₀" => AdjoinRoot.root W.polynomial
local notation "ι₀" => algebraMap R W.CoordinateRing

theorem trace_basis_u_differential_deriv [W.IsElliptic] :
    ∃ ω : KaehlerDifferential R W.CoordinateRing, ∃ d : Derivation R W.CoordinateRing W.CoordinateRing,
      D R _ x₀ = (2*y₀ + ι₀ W.a₁*x₀ + ι₀ W.a₃) • ω ∧
      D R _ y₀ = (3*x₀^2 + 2*ι₀ W.a₂*x₀ + ι₀ W.a₄ - ι₀ W.a₁*y₀) • ω ∧
      d.liftKaehlerDifferential ω = 1 ∧ Function.Bijective d.liftKaehlerDifferential := by
  have hc (p : R[X]) : AdjoinRoot.mk W.polynomial (C p) = AdjoinRoot.of W.polynomial p := rfl
  have hcc (a : R) : AdjoinRoot.of W.polynomial (C a) = ι₀ a := rfl
  have dx : AdjoinRoot.mk W.polynomial (tracePlaneDx W.polynomial) =
      ι₀ W.a₁*y₀ - (3*x₀^2 + 2*ι₀ W.a₂*x₀ + ι₀ W.a₄) := by
    conv in (tracePlaneDx W.polynomial) => unfold Affine.polynomial
    simp only [map_sub,map_add,Derivation.leibniz,pow_succ,pow_zero,Derivation.map_one_eq_zero,derivative_one,trace_plane_dx_X,trace_plane_dx_C,
      smul_eq_mul,derivative_add,derivative_mul,derivative_X_pow,derivative_C,derivative_X,
      map_mul,map_pow,hc,hcc,AdjoinRoot.mk_X,map_zero,map_one,map_natCast,map_ofNat]
    ring
  have dy : AdjoinRoot.mk W.polynomial (tracePlaneDy W.polynomial) =
      2*y₀ + ι₀ W.a₁*x₀ + ι₀ W.a₃ := by
    conv in (tracePlaneDy W.polynomial) => unfold Affine.polynomial
    simp only [trace_plane_dy_apply,derivative_add,derivative_sub,derivative_mul,pow_succ,pow_zero,derivative_one,
      derivative_C,derivative_X,map_add,map_sub,map_mul,map_pow,hc,hcc,AdjoinRoot.mk_X,
      map_zero,map_one,map_natCast,map_ofNat]
    ring
  have cop : IsCoprime (AdjoinRoot.mk W.polynomial (tracePlaneDx W.polynomial))
      (AdjoinRoot.mk W.polynomial (tracePlaneDy W.polynomial)) := by
    rw [dx,dy]
    exact smooth_partials_coprime _ (trace_transport_u_equation W (AlgHom.id R W.CoordinateRing))
  obtain ⟨ω,d,hx,hy,hω,hbij⟩ := trace_plane_basis_forms W.polynomial cop
  rw [dy] at hx
  rw [dx,neg_sub] at hy
  exact ⟨ω,d,hx,hy,hω,hbij⟩

theorem trace_basis_u_differential [W.IsElliptic] :
    ∃ ω : KaehlerDifferential R W.CoordinateRing,
      D R _ x₀ = (2*y₀ + ι₀ W.a₁*x₀ + ι₀ W.a₃) • ω ∧
      D R _ y₀ = (3*x₀^2 + 2*ι₀ W.a₂*x₀ + ι₀ W.a₄ - ι₀ W.a₁*y₀) • ω ∧
      Function.Bijective (fun a : W.CoordinateRing => a • ω) := by
  obtain ⟨ω,d,hx,hy,he,hbij⟩ := trace_basis_u_differential_deriv W
  have h (a : W.CoordinateRing) : d.liftKaehlerDifferential (a • ω) = a := by
    rw [map_smul,he,smul_eq_mul,mul_one]
  refine ⟨ω,hx,hy,?_,?_⟩
  · exact Function.LeftInverse.injective (f := fun a : W.CoordinateRing => a • ω)
      (g := d.liftKaehlerDifferential) h
  · exact fun z => ⟨d.liftKaehlerDifferential z,hbij.1 (h _)⟩

end Q484.Crystal






