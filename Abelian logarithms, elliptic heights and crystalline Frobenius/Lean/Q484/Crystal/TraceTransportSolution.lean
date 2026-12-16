import Q484.Crystal.TraceTransportConstruct
import Q484.Crystal.TraceTransportForward
import Q484.Crystal.TraceTransportBounds
import Q484.Crystal.TraceTransportRightDet
import Q484.Crystal.TraceTransportSummable

namespace Q484.Crystal
open MvPowerSeries
set_option maxHeartbeats 5000000

/-- The reverse isogeny is used only on the constant fibre. The horizontal
solution and its inverse are constructed from the relative Frobenius. -/
theorem trace_transport_solution {σ K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] (q : ℕ) (hq : 1 < q)
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (hM : ∀ i, (M i).trace = 0)
    (hF : ∀ i : σ, F.map (pderiv i) =
      (((q : MvPowerSeries σ K) * X i^(q-1)) • (M i).map (expand (σ := σ) (R := K) q (by omega))) * F - F * M i) :
    ∃ P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ R.map constantCoeff = 1 ∧ P * R = 1 ∧ R * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, R.map (pderiv i) = -(R * M i)) ∧
      F * P = P.map (expand (σ := σ) (R := K) q (by omega)) * (F.map constantCoeff).map C ∧
      ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ) * d.degree) ∧
        ‖coeff d (R i j)‖ ≤ max 1 ((q : ℝ) * d.degree) := by
  have nq : q ≠ 0 := by omega
  let φ : MvPowerSeries σ K →+* MvPowerSeries σ K := (expand (σ := σ) (R := K) q nq).toRingHom
  let U := ((q : K)⁻¹ • V).map (C : K →+* MvPowerSeries σ K)
  obtain ⟨R,⟨r0,r,dr⟩,_⟩ := trace_transport_construct q hq M F V prod hF
  obtain ⟨detR,rp,pr,dp,p0⟩ := trace_transport_right_det M R dr r0 hM
  have fp := trace_transport_forward q (Nat.cast_ne_zero.mpr nq) V _ prod φ U R
    R.adjugate F rfl r rp pr
  refine ⟨R.adjugate,R,p0,r0,pr,rp,dp,dr,fp,?_⟩
  have s0 : ∀ i j, ‖coeff 0 (R i j)‖ ≤ 1 := by
    intro i j
    change ‖(R.map constantCoeff) i j‖ ≤ 1
    rw [r0,Matrix.one_apply]
    split <;> simp
  have hb := trace_transport_inverse q hq φ (trace_transport_coeff q nq) U R F
    (trace_transport_forward_bound σ q V hv bound) s0 integral r
  intro i j d
  have hd := trace_transport_det_mv M R.adjugate dp p0 hM
  exact ⟨trace_transport_adj_mv R.adjugate R hd pr d _ (fun a b => hb a b d) i j,hb i j d⟩

end Q484.Crystal

