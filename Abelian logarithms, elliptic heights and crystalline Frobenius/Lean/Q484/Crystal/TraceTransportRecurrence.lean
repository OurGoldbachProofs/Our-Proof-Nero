import Mathlib

namespace Q484.Crystal
open Matrix

theorem trace_transport_map_one {A B : Type*} [CommRing A] [CommRing B]
    (P R : Matrix (Fin 2) (Fin 2) A) (h : P * R = 1) (φ : A →+* B) :
    P.map φ * R.map φ = 1 := by
  ext i j
  have e := congrArg φ (congrFun (congrFun h i) j)
  by_cases he : i = j <;>
    simpa only [Matrix.mul_apply,Matrix.one_apply,Matrix.map_apply,map_sum,map_mul,
      he,if_true,if_false,map_zero,map_one] using e

theorem trace_transport_recurrence {A : Type*} [CommRing A]
    (P F F₀ U : Matrix (Fin 2) (Fin 2) A) (φ : A →+* A)
    (hP : P.det = 1) (eq : F * P = P.map φ * F₀) (hU : U * F₀ = 1) :
    P.adjugate = U * P.adjugate.map φ * F := by
  have right : P * P.adjugate = 1 := by rw [Matrix.mul_adjugate,hP,one_smul]
  have left : P.adjugate * P = 1 := by rw [Matrix.adjugate_mul,hP,one_smul]
  have hmap := trace_transport_map_one _ _ left φ
  have e : U * P.adjugate.map φ * F * P = 1 := by
    rw [mul_assoc,eq,← mul_assoc, mul_assoc U, hmap,mul_one,hU]
  calc
    _ = (U * P.adjugate.map φ * F * P) * P.adjugate := by rw [e,one_mul]
    _ = _ := by rw [mul_assoc,right,mul_one]

theorem trace_transport_initial {A B : Type*} [CommRing A] [CommRing B]
    (P : Matrix (Fin 2) (Fin 2) A) (φ : A →+* B)
    (hP : P.det = 1) (h0 : P.map φ = 1) :
    P.adjugate.map φ = 1 := by
  have right : P * P.adjugate = 1 := by rw [Matrix.mul_adjugate,hP,one_smul]
  have e := trace_transport_map_one _ _ right φ
  rwa [h0,one_mul] at e

end Q484.Crystal
