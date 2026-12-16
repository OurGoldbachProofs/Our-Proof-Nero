import Q484.Crystal.TraceTransportRecurrence
import Q484.Crystal.TraceTransportConstant
import Q484.Crystal.TraceTransportInverse
import Q484.Crystal.TraceTransportAdj

namespace Q484.Crystal
open MvPowerSeries
set_option maxHeartbeats 2800000

theorem trace_transport_bounds {σ K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] (q : ℕ) (hq : 1 < q)
    (φ : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hφ : ∀ f d, coeff d (φ f) = 0 ∨ ∃ a, q • a = d ∧ coeff d (φ f) = coeff a f)
    (P F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (hF : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (hP : P.det = 1) (h0 : P.map constantCoeff = 1)
    (eq : F * P = P.map φ * (F.map constantCoeff).map C)
    (d : σ →₀ ℕ) (i j : Fin 2) :
    ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ) * d.degree) ∧
    ‖coeff d (P.adjugate i j)‖ ≤ max 1 ((q : ℝ) * d.degree) := by
  obtain ⟨U,hu,hU⟩ := trace_transport_constant σ q (by omega) V _ prod hv bound
  have eqR := trace_transport_recurrence P F _ U φ hP eq hu
  have e := trace_transport_initial P constantCoeff hP h0
  have hR : ∀ a b, ‖coeff 0 (P.adjugate a b)‖ ≤ 1 := by
    intro a b
    change ‖(P.adjugate.map constantCoeff) a b‖ ≤ 1
    rw [e,Matrix.one_apply]
    split <;> simp
  have right : P * P.adjugate = 1 := by rw [Matrix.mul_adjugate,hP,one_smul]
  have hb := fun a b => trace_transport_inverse q hq φ hφ U P.adjugate F hU hR hF eqR a b d
  exact ⟨trace_transport_adj_mv P P.adjugate hP right d _ hb i j,hb i j⟩

end Q484.Crystal
