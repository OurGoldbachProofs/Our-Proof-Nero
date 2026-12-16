import Mathlib

namespace Q484.Crystal

/-- The rank-two determinant equation for the column convention dP = M P. -/
theorem trace_transport_det_deriv {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (M P : Matrix (Fin 2) (Fin 2) A)
    (hP : ∀ i j, D (P i j) = (M * P) i j) :
    D P.det = M.trace * P.det := by
  simp only [Matrix.det_fin_two,Matrix.trace_fin_two,map_sub,Derivation.leibniz,
    smul_eq_mul,hP,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem trace_transport_det_image {A B : Type*} [CommRing A] [CommRing B]
    (P : Matrix (Fin 2) (Fin 2) A) (h : P.det = 1) (φ : A →+* B) :
    (P.map φ).det = 1 :=
  (φ.map_det P).symm.trans ((congrArg φ h).trans (map_one φ))

variable {σ K : Type*} [Field K] [CharZero K]

/-- The five deformation variables of §7.1 may be replaced by any index type. -/
theorem trace_transport_det_mv (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (hP : ∀ a, P.map (MvPowerSeries.pderiv a) = M a * P)
    (h0 : P.map MvPowerSeries.constantCoeff = 1)
    (hM : ∀ a, (M a).trace = 0) : P.det = 1 := by
  apply MvPowerSeries.pderiv.ext
  · intro a
    have hd := trace_transport_det_deriv (MvPowerSeries.pderiv a) (M a) P
      (fun i j => congrArg (fun Q => Q i j) (hP a))
    rw [hd,hM,zero_mul,MvPowerSeries.pderiv_one]
  · rw [RingHom.map_det,map_one]
    change (P.map MvPowerSeries.constantCoeff).det = 1
    rw [h0,Matrix.det_one]

theorem trace_transport_det_mv_map (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (hP : ∀ a, P.map (MvPowerSeries.pderiv a) = M a * P)
    (h0 : P.map MvPowerSeries.constantCoeff = 1)
    (hM : ∀ a, (M a).trace = 0)
    {B : Type*} [CommRing B] (φ : MvPowerSeries σ K →+* B) :
    (P.map φ).det = 1 :=
  trace_transport_det_image P (trace_transport_det_mv M P hP h0 hM) φ

theorem trace_transport_det (M P : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (hP : ∀ i j, PowerSeries.derivative (P i j) = (M * P) i j)
    (h0 : P.map PowerSeries.constantCoeff = 1)
    (hM : M.trace = 0) : P.det = 1 := by
  apply PowerSeries.derivative.ext
  · rw [trace_transport_det_deriv PowerSeries.derivative M P hP,hM,zero_mul,
      PowerSeries.derivative_one]
  · rw [RingHom.map_det,map_one]
    change (P.map PowerSeries.constantCoeff).det = 1
    rw [h0,Matrix.det_one]

theorem trace_transport_det_map (M P : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (hP : P.map PowerSeries.derivative = M * P)
    (h0 : P.map PowerSeries.constantCoeff = 1)
    (hM : M.trace = 0) : P.det = 1 :=
  trace_transport_det M P (fun i j => congrArg (fun Q => Q i j) hP) h0 hM

end Q484.Crystal
