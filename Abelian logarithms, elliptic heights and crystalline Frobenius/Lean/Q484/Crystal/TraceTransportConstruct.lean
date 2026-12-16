import Q484.Crystal.TraceTransportFixed
import Q484.Crystal.TraceTransportContract
import Q484.Crystal.TraceTransportCoeff
import Q484.Crystal.TraceTransportConstantStep
import Q484.Crystal.TraceTransportDefectEq
import Q484.Crystal.TraceTransportDefect
import Q484.Crystal.TraceTransportExpand

namespace Q484.Crystal
open MvPowerSeries
set_option maxHeartbeats 4000000

theorem trace_transport_construct {σ K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 1 < q)
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hF : ∀ i : σ, F.map (pderiv i) =
      (((q : MvPowerSeries σ K) * X i^(q-1)) • (M i).map (expand (σ := σ) (R := K) q (by omega))) * F - F * M i) :
    let U := ((q : K)⁻¹ • V).map (C : K →+* MvPowerSeries σ K)
    ∃! R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K), R.map constantCoeff = 1 ∧
      R = U * R.map (expand (σ := σ) (R := K) q (by omega)) * F ∧
      ∀ i : σ, R.map (pderiv i) = -(R * M i) := by
  intro U
  have nq : q ≠ 0 := by omega
  let φ : MvPowerSeries σ K →+* MvPowerSeries σ K := (expand (σ := σ) (R := K) q nq).toRingHom
  let T := fun R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K) => U * R.map φ * F
  obtain ⟨init,du⟩ := trace_transport_constant_step q nq V _ prod F rfl
  have contract := trace_transport_contract q hq φ (trace_transport_coeff q nq) U F
  obtain ⟨R,⟨r0,r⟩,unique⟩ := trace_transport_fixed T init contract
  refine ⟨R,⟨r0,r,?_⟩,fun S h => unique S ⟨h.1,h.2.1⟩⟩
  intro i
  have eq := trace_transport_defect_of_chain (pderiv i) φ
    ((q : MvPowerSeries σ K) * X i^(q-1)) U R (M i) F (du i) r (hF i)
    (trace_pderiv_expand q nq i)
  exact eq_neg_of_add_eq_zero_left (trace_transport_defect q hq i U _ F eq)

end Q484.Crystal

