import Q484.Crystal.KahlerWedge

noncomputable section
namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 1000000

def tracePlaneDx : Derivation R R[X][X] R[X][X] :=
  PolynomialModule.equivPolynomialSelf.compDer (derivative' : Derivation R R[X] R[X]).mapCoeffs

def tracePlaneDy : Derivation R R[X][X] R[X][X] :=
  (derivative' : Derivation R[X] R[X][X] R[X][X]).restrictScalars R

@[simp] theorem trace_plane_dx_X : tracePlaneDx (X : R[X][X]) = 0 := by
  rw [← monomial_one_one_eq_X]
  simp [tracePlaneDx]

@[simp] theorem trace_plane_dx_C (p : R[X]) : tracePlaneDx (C p) = C (derivative p) := by
  simp [tracePlaneDx, ← monomial_zero_left]

@[simp] theorem trace_plane_dy_apply (P : R[X][X]) : tracePlaneDy P = derivative P := rfl

def tracePlaneJac (H : R[X][X]) : Derivation R R[X][X] R[X][X] :=
  tracePlaneDy H • tracePlaneDx - tracePlaneDx H • tracePlaneDy

theorem trace_plane_jac_apply (H P : R[X][X]) :
    tracePlaneJac H P = tracePlaneDy H * tracePlaneDx P - tracePlaneDx H * tracePlaneDy P := rfl

theorem trace_plane_deriv (H : R[X][X]) :
    ∃ d : Derivation R (AdjoinRoot H) (AdjoinRoot H),
      ∀ P, d (AdjoinRoot.mk H P) = AdjoinRoot.mk H (tracePlaneJac H P) := by
  let q := (AdjoinRoot.mkₐ H).restrictScalars R
  have surj : Function.Surjective q := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih P => exact ⟨P,rfl⟩
  have he : tracePlaneJac H H = 0 := by rw [trace_plane_jac_apply,mul_comm,sub_self]
  have ker : ∀ z, q z = 0 → q (tracePlaneJac H z) = 0 := by
    intro z hz
    change AdjoinRoot.mk H z = 0 at hz
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_eq_zero.mp hz
    have hq : q H = 0 := AdjoinRoot.mk_self
    rw [Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul,map_mul,hq,zero_mul]
  exact ⟨Derivation.liftOfSurjective (d := tracePlaneJac H) surj ker,
    fun P => Derivation.liftOfSurjective_apply (d := tracePlaneJac H) surj ker P⟩

theorem trace_plane_d_mk (H P : R[X][X]) :
    D R (AdjoinRoot H) (AdjoinRoot.mk H P) =
      AdjoinRoot.mk H (tracePlaneDx P) • D R _ (AdjoinRoot.of H X) +
      AdjoinRoot.mk H (tracePlaneDy P) • D R _ (AdjoinRoot.root H) := by
  induction P using Polynomial.induction_on with
  | C p =>
    rw [trace_plane_dx_C,trace_plane_dy_apply,derivative_C,map_zero,zero_smul,add_zero]
    change D R _ (AdjoinRoot.of H p) = AdjoinRoot.of H (derivative p) • D R _ (AdjoinRoot.of H X)
    have e : AdjoinRoot.ofAlgHom R H = aeval (AdjoinRoot.of H X) :=
      Polynomial.algHom_ext (aeval_X _).symm
    have h (q : R[X]) : AdjoinRoot.of H q = aeval (AdjoinRoot.of H X) q :=
      DFunLike.congr_fun e q
    rw [h p,h (derivative p),Derivation.map_aeval]
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_smul]
    module
  | monomial n p ih =>
    rw [pow_succ,← mul_assoc,map_mul,Derivation.leibniz,ih]
    simp only [Derivation.leibniz,trace_plane_dx_X,
      show tracePlaneDy (X : R[X][X]) = 1 from derivative_X,
      smul_eq_mul,mul_zero,mul_one,add_zero,zero_add,map_mul,map_add,AdjoinRoot.mk_X]
    module

end Q484.Crystal
