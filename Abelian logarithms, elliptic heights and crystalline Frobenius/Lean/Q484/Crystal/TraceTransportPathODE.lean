import Q484.Crystal.TraceTransportDefectEq

namespace Q484.Crystal
open PowerSeries
variable {K n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1200000

theorem trace_transport_path_unique (M Q L : Matrix n n (PowerSeries K))
    (hQ : Q.map derivative = M * Q) (q0 : Q.map constantCoeff = 1)
    (hL : L.map derivative = M * L) (h0 : L.map constantCoeff = 1) : Q = L := by
  have unit : IsUnit L.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    change IsUnit (L.map constantCoeff).det
    rw [h0,Matrix.det_one]
    exact isUnit_one
  let Y := L⁻¹ * Q
  have eq : L * Y = Q := by
    unfold Y
    rw [← mul_assoc,Matrix.mul_nonsing_inv L unit,one_mul]
  have dy := congrArg (fun A : Matrix n n (PowerSeries K) => A.map derivative) eq
  change (L * Y).map derivative = Q.map derivative at dy
  rw [trace_transport_deriv_mul,hL,hQ,mul_assoc,eq] at dy
  have zero : Y.map derivative = 0 := by
    apply ((Matrix.isUnit_iff_isUnit_det L).mpr unit).mul_left_cancel
    rw [mul_zero]
    exact add_left_cancel (dy.trans (add_zero (M * Q)).symm)
  have init : Y.map constantCoeff = 1 := by
    have e := congrArg (fun A : Matrix n n (PowerSeries K) => A.map constantCoeff) eq
    change (L * Y).map constantCoeff = Q.map constantCoeff at e
    rwa [Matrix.map_mul,h0,one_mul,q0] at e
  have y : Y = 1 := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.derivative.ext
    · have e : derivative (Y i j) = 0 := congrArg (fun A => A i j) zero
      rw [e,Matrix.one_apply]
      split <;> simp
    · have e : constantCoeff (Y i j) = (1 : Matrix n n K) i j :=
        congrArg (fun A => A i j) init
      rw [e,Matrix.one_apply,Matrix.one_apply]
      split <;> simp
  rw [← eq,y,mul_one]

theorem trace_transport_path_ode (M P L : Matrix n n (PowerSeries K)) (B : Matrix n n K)
    (hP : P.map derivative = M * P) (hB : P.map constantCoeff * B = 1)
    (hL : L.map derivative = M * L) (h0 : L.map constantCoeff = 1) :
    P * B.map C = L := by
  have dc : (B.map (C : K →+* PowerSeries K)).map derivative = 0 := by
    apply Matrix.ext
    intro i j
    exact derivative_C
  have cc : (B.map (C : K →+* PowerSeries K)).map constantCoeff = B := by
    apply Matrix.ext
    intro i j
    simp
  refine trace_transport_path_unique M _ L ?_ ?_ hL h0
  · rw [trace_transport_deriv_mul,hP,dc,mul_zero,add_zero,mul_assoc]
  · rw [Matrix.map_mul,cc,hB]

end Q484.Crystal
