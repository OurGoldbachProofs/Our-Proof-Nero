import Q484.Crystal.Preparation

namespace Q484.Crystal

variable {F K : Type*} [Field F] [NormedField K] [Algebra F K]

theorem finite_lift_root (Q : Polynomial F) (hq : Q ≠ 0) (z : K)
    (hz : (Q.map (algebraMap F K)).IsRoot z) :
    IsAlgebraic F z ∧ FiniteDimensional F (IntermediateField.adjoin F ({z} : Set K)) := by
  have ha : IsAlgebraic F z := by
    refine ⟨Q, hq, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hz
  exact ⟨ha, IntermediateField.adjoin.finiteDimensional ha.isIntegral⟩

/-- The coefficient ring may be the valuation ring inside K. -/
theorem finite_lift_coeff (R : Subring K) (hr : ∀ x ∈ R, ‖x‖ ≤ 1)
    (s : PowerSeries K) (hs : ∀ i, s.coeff i ∈ R) :
    ∀ i, ‖s.coeff i‖ ≤ 1 := fun i => hr _ (hs i)

theorem finite_preparation_fixed_point [CompleteSpace K] [IsAlgClosed K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (Q : Polynomial F) (hq : Q ≠ 0)
    (P : Polynomial K) (hp : P = Q.map (algebraMap F K))
    (hm : P.Monic) (hd : P.natDegree ≠ 0)
    (hc : ∀ i < P.natDegree, ‖P.coeff i‖ < 1)
    (s u : PowerSeries K) (h : s - PowerSeries.X = u * (P : PowerSeries K))
    (hs : ∀ i, s.coeff i ∈ Metric.closedBall (0 : K) 1)
    (hu : ∀ i, u.coeff i ∈ Metric.closedBall (0 : K) 1) :
    ∃ z : K, ‖z‖ < 1 ∧ P.IsRoot z ∧ HasSum (fun i : ℕ => s.coeff i * z ^ i) z ∧
      IsAlgebraic F z ∧ FiniteDimensional F (IntermediateField.adjoin F ({z} : Set K)) := by
  obtain ⟨z, hb, hz, he⟩ := preparation_fixed_point ultra P hm hd hc s u h 1
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hu)
  exact ⟨z, hb, hz, he, finite_lift_root Q hq z (hp ▸ hz)⟩

end Q484.Crystal
