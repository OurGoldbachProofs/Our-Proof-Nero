import Q484.Signed.SigmaPointUnique

namespace Q484.Signed
open Filter Topology PowerSeries

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] {E : WeierstrassCurve K} {v : PowerSeries K}

theorem cm_sum_chart (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (d : SigmaFormalChart E v) {ι : Type*} [Finite ι]
    (P : ι → E.toAffine.Point) (q : ι → K)
    (n : ℕ) (hn : 0 < n)
    (pts : ∀ m : ℕ, 0 < m → n ∣ m → ∀ i, d.atPoint ((m : K)*q i) (m • P i))
    (ray : ∀ i j, q i ≠ q j → q i + q j ≠ 0 →
      ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → ∀ A B, d.atPoint (z*q i) A → d.atPoint (z*q j) B →
        d.atPoint (z*(q i+q j)) (A+B)) :
    ∃ N : ℕ, 0 < N ∧ n ∣ N ∧ ∀ m : ℕ, 0 < m → N ∣ m →
      ∀ i j, q i + q j ≠ 0 → d.atPoint ((m : K)*(q i+q j)) (m • (P i + P j)) := by
  have near : ∀ᶠ z in 𝓝 (0 : K), ∀ i j, q i ≠ q j → q i + q j ≠ 0 →
      z ≠ 0 → ∀ A B, d.atPoint (z*q i) A → d.atPoint (z*q j) B →
        d.atPoint (z*(q i+q j)) (A+B) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : q i ≠ q j ∧ q i + q j ≠ 0
    · exact (ray i j h.1 h.2).mono fun _ H _ _ => H
    · exact Eventually.of_forall fun _ a b => (h ⟨a,b⟩).elim
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp near
  have hp : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).eventually
    (Metric.ball_mem_nhds (0 : K) hr)).exists
  rw [dist_zero_right] at hk
  refine ⟨n*p^k,Nat.mul_pos hn (pow_pos (Fact.out : p.Prime).pos _),dvd_mul_right _ _,?_⟩
  intro m hm hd i j hsum
  have hnm := dvd_trans (dvd_mul_right n (p^k)) hd
  rw [smul_add]
  by_cases h : q i = q j
  · have hi := pts m hm hnm i
    have hj := pts m hm hnm j
    rw [← h] at hj
    rw [← h, ← SigmaFormalChart.atPoint_unique hi hj, ← two_smul ℕ (m • P i), ← mul_smul,
      ← two_mul, ← mul_assoc, mul_comm (m : K) 2]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      pts (2*m) (by omega) (dvd_mul_of_dvd_right hnm 2) i
  have hsmall : (m : K) ∈ Metric.ball (0 : K) r := by
    rw [Metric.mem_ball,dist_zero_right]
    obtain ⟨a,ha⟩ := dvd_trans (dvd_mul_left (p^k) n) hd
    rw [ha,Nat.cast_mul,Nat.cast_pow,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K a)) hk
  exact ball hsmall i j h hsum (Nat.cast_ne_zero.mpr hm.ne') _ _
    (pts m hm hnm i) (pts m hm hnm j)

end Q484.Signed


