import Q484.Crystal.TraceTransportBasisLaurent

namespace Q484.Crystal
open Polynomial
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
  (x y : B) (e : B ≃ₗ[R] (Fin 3 → R[X]))
  (he : ∀ f, e.symm f = ∑ i : Fin 3, x^(i:ℕ) * aeval y (f i))
include he

theorem trace_transport_basis_single (r : R) (j : Fin 3) :
    e (algebraMap R B r * x^(j:ℕ)) = fun i => if i = j then C r else 0 := by
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply, he, Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i _ hij
    simp [hij]
  · simp

theorem trace_transport_basis_const (r : R) :
    e (algebraMap R B r) = traceLaurentConst r := by
  change e (algebraMap R B r) = fun i : Fin 3 => if i = 0 then C r else 0
  simpa only [Fin.val_zero, pow_zero, mul_one] using trace_transport_basis_single x y e he r 0

theorem trace_transport_basis_mul (f : Fin 3 → R[X]) :
    e.symm (fun i => X * f i) = y * e.symm f := by
  rw [he, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_X, mul_left_comm]

theorem trace_transport_basis_sq (r : R) :
    e (algebraMap R B r * x^2) = fun i => if i = 2 then C r else 0 :=
  trace_transport_basis_single x y e he r 2

end Q484.Crystal

