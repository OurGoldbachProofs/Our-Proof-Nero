import Mathlib

namespace Q484.Crystal

variable {R S : Type*} [CommRing R] [CommRing S]

def traceTransportRowMatrix (L : (R × R) →ₗ[R] (R × R)) : Matrix (Fin 2) (Fin 2) R :=
  !![(L (1,0)).1, (L (1,0)).2; (L (0,1)).1, (L (0,1)).2]

theorem traceTransportRowMatrix_id :
    traceTransportRowMatrix (LinearMap.id : (R × R) →ₗ[R] (R × R)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceTransportRowMatrix, Matrix.one_apply]

theorem traceTransportRowMatrix_apply (L : (R × R) →ₗ[R] (R × R)) (v : R × R) :
    L v = (v.1 * (L (1,0)).1 + v.2 * (L (0,1)).1,
           v.1 * (L (1,0)).2 + v.2 * (L (0,1)).2) := by
  have hv : v = v.1 • ((1,0) : R × R) + v.2 • ((0,1) : R × R) := by
    ext <;> simp
  calc
    L v = L (v.1 • ((1,0) : R × R) + v.2 • ((0,1) : R × R)) := congrArg L hv
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

theorem traceTransportRowMatrix_comp (L M : (R × R) →ₗ[R] (R × R)) :
    traceTransportRowMatrix (L.comp M) = traceTransportRowMatrix M * traceTransportRowMatrix L := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceTransportRowMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      traceTransportRowMatrix_apply L (M (1,0)), traceTransportRowMatrix_apply L (M (0,1))]

theorem traceTransportRowMatrix_map (f : R →+* S)
    (L : (R × R) →ₗ[R] (R × R)) (L' : (S × S) →ₗ[S] (S × S))
    (h : ∀ v : R × R, L' (f v.1, f v.2) = (f (L v).1, f (L v).2)) :
    (traceTransportRowMatrix L).map f = traceTransportRowMatrix L' := by
  have e := h (1,0)
  have d := h (0,1)
  simp only [map_zero,map_one] at e d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceTransportRowMatrix,e,d]

end Q484.Crystal
