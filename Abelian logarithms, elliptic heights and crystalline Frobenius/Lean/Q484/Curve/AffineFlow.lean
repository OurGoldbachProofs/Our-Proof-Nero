import Q484.Local.ChartFlow
import Q484.Local.FlowBall
import Q484.Local.FlowTangent
import Q484.Geometry.InverseCoordinates

namespace Q484.Curve
open Filter Topology Q484.Local Q484.Geometry
variable {L R : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [CommRing R] [Algebra L R]

set_option maxHeartbeats 1000000 in
theorem affine_flow_at_point (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    [Algebra.FiniteType L R] (D : Derivation L R R) (ev : R →ₐ[L] L) :
    ∃ g : L → R →ₐ[L] L, g 0 = ev ∧ ∀ a : R,
      AnalyticAt L (fun z => g z a) 0 ∧ HasDerivAt (fun z => g z a) (ev (D a)) 0 := by
  classical
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType L R).1
  let X : ↥s → R := Subtype.val
  let w := fun i => ‖ev (X i)‖ + 1
  have hw : ∀ i, 0 < w i := fun i => by unfold w; positivity
  have he : ∀ i, ‖ev (X i)‖ ≤ w i := fun i => le_add_of_nonneg_right zero_le_one
  have gen : ∀ a : R, ∃ P : MvPolynomial (↥s) L, MvPolynomial.aeval X P = a := by
    intro a
    rw [← Set.mem_range, ← AlgHom.coe_range, ← Algebra.adjoin_eq_range, SetLike.mem_coe, hs]
    apply Algebra.mem_top
  let d := D.toLinearMap.toAddMonoidHom
  have hc : ∀ a : L, d (algebraMap L R a) = 0 := D.map_algebraMap
  have hl : ∀ a b, d (a*b) = d a * b + a * d b := by
    intro a b
    change D (a*b) = D a * b + a * D b
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
  obtain ⟨r,hr,h⟩ := generatedChartFlow p ultra X w hw gen d hc hl
  let pts := fun z (hz : ‖z‖ < r) => h ev he 0 z (by simpa using hr) hz
  let g : L → R →ₐ[L] L := fun z => if hz : ‖z‖ < r then (pts z hz).choose else ev
  have eq (a : R) : (fun z => g z a) =ᶠ[𝓝 0] fun z =>
      ∑' n : ℕ, ev (d^[n] a) * (n.factorial : L)⁻¹ * z ^ n := by
    filter_upwards [Metric.ball_mem_nhds (0 : L) hr] with z hz
    have hz' : ‖z‖ < r := by simpa [Metric.mem_ball] using hz
    unfold g
    rw [dite_eq_left hz']
    exact (pts z hz').choose_spec.2.1 a
  refine ⟨g, ?_, ?_⟩
  · ext a
    refine (eq a).eq_of_nhds.trans ?_
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_pow hn, mul_zero]
  obtain ⟨B,hb,dx⟩ := generatedDerivativeBound X w hw gen d
  intro a
  obtain ⟨P,rfl⟩ := gen a
  obtain ⟨M,hM⟩ := generatedChartBound X w P
  have hball := padicFlowBall p ultra X w d hc hl hb dx ev he hM
  have hradius := padicChartRadius p ultra X w d hc hl hb dx
  have hbound := (hradius.2 ev he _ M hM 0 (by simpa using hradius.1)).2
  refine ⟨hball.analyticAt.congr (eq _).symm, ?_⟩
  apply HasDerivAt.congr_of_eventuallyEq _ (eq _)
  have hder := flowSeriesDeriv ultra
    (fun n => ev (d^[n] (MvPolynomial.aeval X P)) * (n.factorial : L)⁻¹)
    hradius.1 hbound
  simp only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, inv_one, mul_one] at hder
  exact hder

end Q484.Curve

