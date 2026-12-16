import Q484.Local.BallPlaces

namespace Q484.Local
open NumberField IsDedekindDomain Module
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

/-- Fan–Wan, Lemma 5.2. Finite balls are represented by a global centre
and a value-group radius. A real place has a real centre, and the
chosen embedding of each complex place fixes its coordinate. -/
def complexBallApproximation (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (s : Finset (FinitePlace K)) (center : FinitePlace K → K)
    (radius : FinitePlace K → ℝ) (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ),
    (∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v) →
    (∀ w, w.IsReal → (c w).im = 0) → (∀ w, 0 < r w) →
    ballThreshold K ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
      ∑ v ∈ s, Real.log (radius v) / finrank ℚ K →
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w

def fullBallApproximation (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (s : Finset (FinitePlace K)) (center : FinitePlace K → K)
    (radius : FinitePlace K → ℝ) (c : InfinitePlace K → ℝ) (r : InfinitePlace K → ℝ),
    (∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v) → (∀ w, 0 < r w) →
    ballThreshold K ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
      ∑ v ∈ s, Real.log (radius v) / finrank ℚ K →
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - (c w : ℂ)‖ ≤ r w

theorem complexBallApproximation.real (fw : complexBallApproximation K) :
    fullBallApproximation K := by
  intro s center radius c r hr
  exact fw s center radius (fun w => (c w : ℂ)) r hr (fun _ _ => rfl)

private theorem valuation_unit_of_finite (q : HeightOneSpectrum (𝓞 K)) (x : K)
    (h : FinitePlace.mk q x ≤ 1) : q.valuation K x ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
  exact (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal q)).mp
    (by exact_mod_cast h)

theorem fullBallApproximation.finite (fw : fullBallApproximation K) :
    finiteBallApproximation K := by
  classical
  intro s center radius hr R hR
  let e := (FinitePlace.equivHeightOneSpectrum (K := K)).symm
  let t := s.map e.toEmbedding
  have hmem (q : HeightOneSpectrum (𝓞 K)) : e q ∈ t ↔ q ∈ s := by
    simp [t]
  have hr' : ∀ v ∈ t, ∃ b : K, b ≠ 0 ∧ v b = v (radius (e.symm v)) := by
    intro v hv
    refine ⟨radius (e.symm v), hr _ ?_, rfl⟩
    exact (hmem _).mp (by simpa using hv)
  have hbudget : ballThreshold K ≤
      (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (Real.exp R)) +
      ∑ v ∈ t, Real.log (v (radius (e.symm v))) / finrank ℚ K := by
    simp only [Real.log_exp, t, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact hR
  obtain ⟨x, away, close, arch⟩ := fw t (fun v => center (e.symm v))
    (fun v => v (radius (e.symm v))) (fun _ => 0) (fun _ => Real.exp R) hr'
    (fun _ => Real.exp_pos _) hbudget
  refine ⟨x, ?_, ?_, ?_⟩
  · intro q hq
    exact valuation_unit_of_finite q _ (away (e q) (mt (hmem q).mp hq))
  · intro q hq
    have hc := close (e q) ((hmem q).mpr hq)
    simp only [Equiv.symm_apply_apply] at hc
    apply valuation_unit_of_finite
    have hp : 0 < e q (radius q) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg _ _)
      (Ne.symm ((map_ne_zero (e q)).mpr (hr q hq)))
    change e q ((x - center q) / radius q) ≤ 1
    rw [map_div₀, div_le_iff₀ hp, one_mul]
    exact hc
  · intro σ
    have ha := arch (InfinitePlace.mk σ)
    rw [Complex.ofReal_zero, sub_zero, InfinitePlace.norm_embedding_eq] at ha
    exact ha

end
end Q484.Local
