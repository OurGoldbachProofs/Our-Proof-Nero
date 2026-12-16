import Q484.Crystal.TraceTransportBasisGap
import Q484.Crystal.TraceTransportBasisLaurent

namespace Q484.Crystal
open Polynomial
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

set_option maxHeartbeats 1500000 in
theorem trace_cech_gap_of_laurent (h : T)
    (b : B ≃ₗ[R] (Fin 3 → R[X])) (c : C ≃ₗ[R] (Fin 3 → R[X]))
    (e : T ≃ₗ[R] (Fin 3 → ℤ →₀ R))
    (bc : ∀ r, b (algebraMap R B r) = traceLaurentConst r)
    (cc : ∀ r, c (algebraMap R C r) = traceLaurentConst r)
    (left : ∀ x, e (algebraMap B T x) = traceLaurentLeft (b x))
    (right : ∀ y, e (algebraMap C T y) = traceLaurentRight (c y))
    (gap : ∀ s : R, e (s • h) = -traceLaurentGap s) :
    TraceCechGap R B C T h where
  injective := by
    intro x y he
    have eq := congrArg b he
    rw [bc,bc] at eq
    apply Polynomial.C_injective
    simpa [traceLaurentConst] using congrFun eq 0
  kernel := by
    intro x y he
    have eq := congrArg e he
    rw [left,right] at eq
    obtain ⟨r,hb,hc⟩ := (trace_laurent_kernel _ _).mp eq
    exact ⟨r,b.injective (hb.trans (bc r).symm),c.injective (hc.trans (cc r).symm)⟩
  span := by
    intro t
    let s := -(e t 2 (-1))
    obtain ⟨u,v,hu⟩ := (trace_laurent_coker_sub (e t) s).mp (neg_neg _).symm
    refine ⟨s,b.symm u,c.symm v,e.injective ?_⟩
    rw [map_add,gap,map_sub,left,right,b.apply_symm_apply,c.apply_symm_apply]
    exact hu.trans (by abel)
  detect := by
    intro s x y he
    have eq := congrArg e he
    rw [gap,map_sub,left,right] at eq
    have hz : (0 : Fin 3 → ℤ →₀ R) 2 (-1) = s := by
      apply (trace_laurent_coker _ s).mpr
      exact ⟨b x,c y,by rw [← eq]; abel⟩
    exact hz.symm

end Q484.Crystal

