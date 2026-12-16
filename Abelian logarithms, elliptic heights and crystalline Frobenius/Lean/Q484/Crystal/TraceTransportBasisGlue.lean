import Q484.Crystal.TraceTransportInfinitySmooth
import Q484.Crystal.TraceTransportOverlapTower

namespace Q484.Crystal
open Polynomial KaehlerDifferential WeierstrassCurve
variable {R T : Type*} [CommRing R] [CommRing T]
set_option maxHeartbeats 2400000

theorem trace_basis_glue_coeff (W : WeierstrassCurve.Affine T) (x y t z : T)
    (he : pdInfinityEq W t z = 0) (ct : t = x*z) (cz : y*z = 1) :
    -(z^2 * (3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y)) = pdInfinityFx W t z ∧
    x * pdInfinityFx W t z + z*(2*y + W.a₁*x + W.a₃) = -pdInfinityFz W t z := by
  subst t
  simp only [pdInfinityEq,pdInfinityFx,pdInfinityFz,Algebra.algebraMap_self_apply] at he ⊢
  constructor
  · linear_combination W.a₁*z * cz
  · have hz : IsUnit z := ⟨⟨z,y,(mul_comm _ _).trans cz,cz⟩,rfl⟩
    apply hz.mul_right_cancel
    linear_combination 3 * he + 2*z * cz

theorem trace_basis_glue_on [Algebra R T] (W : WeierstrassCurve.Affine T) [W.IsElliptic]
    (x y t z : T) (ω v : KaehlerDifferential R T)
    (he : pdInfinityEq W t z = 0) (ct : t = x*z) (cz : y*z = 1)
    (dx : D R T x = (2*y + W.a₁*x + W.a₃) • ω)
    (dy : D R T y = (3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y) • ω)
    (dt : D R T t = (-pdInfinityFz W t z) • v)
    (dz : D R T z = pdInfinityFx W t z • v) : ω = v := by
  obtain ⟨hz,ht⟩ := trace_basis_glue_coeff W x y t z he ct cz
  have hz' : D R T z = pdInfinityFx W t z • ω := by
    have h := congrArg (D R T) cz
    rw [Derivation.leibniz,Derivation.map_one_eq_zero] at h
    have e := congrArg (fun w : KaehlerDifferential R T => z • w) h
    change z • (y • D R T z + z • D R T y) = z • (0 : KaehlerDifferential R T) at e
    rw [smul_add,smul_smul,smul_smul,mul_comm z y,cz,one_smul,smul_zero,← sq] at e
    rw [eq_neg_of_add_eq_zero_left e,dy,smul_smul,← neg_smul,hz]
  have ht' : D R T t = (-pdInfinityFz W t z) • ω := by
    calc
      D R T t = D R T (x*z) := congrArg (D R T) ct
      _ = _ := by rw [Derivation.leibniz,hz',dx,smul_smul,smul_smul,← add_smul,ht]
  obtain ⟨a,b,ab⟩ := trace_transport_inf_smooth W t z he
  have hx := hz'.symm.trans dz
  have hy := ht'.symm.trans dt
  rw [neg_smul,neg_smul,neg_inj] at hy
  calc
    ω = a • (pdInfinityFx W t z • ω) + b • (pdInfinityFz W t z • ω) := by
      rw [← mul_smul,← mul_smul,← add_smul,ab,one_smul]
    _ = v := by rw [hx,hy,← mul_smul,← mul_smul,← add_smul,ab,one_smul]

variable (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "xx" => AdjoinRoot.of W.polynomial X
local notation "yy" => AdjoinRoot.root W.polynomial
local notation "tt" => AdjoinRoot.of (pdInfinityPolynomial W) X
local notation "zz" => AdjoinRoot.root (pdInfinityPolynomial W)

theorem trace_transport_basis_glue (A : Type*) [CommRing A] [Algebra R A]
    [Algebra U A] [Algebra V A] [IsScalarTower R U A] [IsScalarTower R V A]
    (ω : KaehlerDifferential R U) (v : KaehlerDifferential R V)
    (ct : pdInfX W A = pdLocX W A * pdInfZ W A) (cz : pdLocY W A * pdInfZ W A = 1)
    (dx : D R U xx = (2*yy + algebraMap R U W.a₁*xx + algebraMap R U W.a₃) • ω)
    (dy : D R U yy = (3*xx^2 + 2*algebraMap R U W.a₂*xx + algebraMap R U W.a₄ -
      algebraMap R U W.a₁*yy) • ω)
    (dt : D R V tt = (-pdInfinityFz W tt zz) • v)
    (dz : D R V zz = pdInfinityFx W tt zz • v) :
    KaehlerDifferential.map R R U A ω = KaehlerDifferential.map R R V A v := by
  have hx := congrArg (KaehlerDifferential.map R R U A) dx
  have hy := congrArg (KaehlerDifferential.map R R U A) dy
  have ht := congrArg (KaehlerDifferential.map R R V A) dt
  have hz := congrArg (KaehlerDifferential.map R R V A) dz
  rw [KaehlerDifferential.map_D,map_smul,← algebraMap_smul A] at hx hy ht hz
  simp only [map_add,map_mul,map_sub,map_ofNat,map_pow,← IsScalarTower.algebraMap_apply R U A]
    at hx hy
  simp only [pdInfinityFx,pdInfinityFz,map_neg,map_add,map_sub,map_mul,map_one,map_ofNat,
    map_pow,← IsScalarTower.algebraMap_apply R V A] at ht hz
  refine trace_basis_glue_on (W.map (algebraMap R A)) (pdLocX W A) (pdLocY W A)
    (pdInfX W A) (pdInfZ W A) _ _ ?_ ct cz hx hy ?_ ?_
  · simpa only [pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using pdInfEquation W A
  · simpa only [pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply,pdInfX,pdInfZ] using ht
  · simpa only [pdInfinityFx,Affine.map,map_a₁,map_a₂,map_a₄,
      Algebra.algebraMap_self_apply,pdInfX,pdInfZ] using hz

end Q484.Crystal
