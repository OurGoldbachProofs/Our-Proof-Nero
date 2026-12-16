import Q484.Signed.CMActualFibre
import Q484.Signed.CMSumActual
import Q484.Signed.CMSumNonzero
import Q484.Signed.CMFibreNonzero

namespace Q484.Signed
open Filter Topology PowerSeries

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K] [DecidableEq K] {E : WeierstrassCurve K} [E.IsElliptic] {v : PowerSeries K}

theorem cm_uniform_fibre (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (d : SigmaFormalChart E v)
    {ι : Type} [Finite ι] (P : ι → E.toAffine.Point) (q : ι → K)
    (n : ℕ) (hn : 0 < n)
    (pts : ∀ m : ℕ, 0 < m → n ∣ m → ∀ i, d.atPoint ((m : K)*q i) (m • P i))
    (free : ∀ i j, ∀ m : ℕ, 0 < m → m • (P i + P j) ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ n ∣ N ∧ ∀ m : ℕ, 0 < m → N ∣ m →
      (∀ i, cmFibreS E (m • P i) ≠ 0) ∧
      (∀ i j, d.atPoint ((m : K) * (q i + q j)) (m • P i + m • P j) ∧
        cmFibreS E (m • P i + m • P j) ≠ 0) := by
  have nz := fun i j => cm_sum_nonzero d h1 h3 P q n hn pts i j (free i j)
  obtain ⟨N,hN,dN,sums⟩ := cm_sum_actual p E h1 h3 d P q n hn pts
  have small (x : K) : ∀ᶠ z in 𝓝 (0 : K), z*x ≠ 0 → ∀ A,
      d.atPoint (z*x) A → cmFibreS E A ≠ 0 := by
    have ht : Tendsto (fun z : K => z*x) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun z : K => z*x) := continuous_id.mul continuous_const
      simpa only [zero_mul] using hc.tendsto (0 : K)
    exact ht.eventually (cm_fibre_nonzero p d)
  have near : ∀ᶠ z in 𝓝 (0 : K), ∀ i j,
      (z*q i ≠ 0 → ∀ A, d.atPoint (z*q i) A → cmFibreS E A ≠ 0) ∧
      (z*(q i + q j) ≠ 0 → ∀ A, d.atPoint (z*(q i + q j)) A → cmFibreS E A ≠ 0) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (small (q i)).and (small (q i + q j))
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp near
  have hp : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).eventually
    (Metric.ball_mem_nhds (0 : K) hr)).exists
  rw [dist_zero_right] at hk
  refine ⟨N*p^k,Nat.mul_pos hN (pow_pos (Fact.out : p.Prime).pos _),dN.trans (dvd_mul_right _ _),?_⟩
  intro m hm hd
  have hNm := dvd_trans (dvd_mul_right N (p^k)) hd
  have hsmall : (m : K) ∈ Metric.ball (0 : K) r := by
    rw [Metric.mem_ball,dist_zero_right]
    obtain ⟨a,ha⟩ := dvd_trans (dvd_mul_left (p^k) N) hd
    rw [ha,Nat.cast_mul,Nat.cast_pow,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K a)) hk
  have nm : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  constructor
  · intro i
    have ni : q i ≠ 0 := fun e => nz i i (by rw [e,zero_add])
    exact (ball hsmall i i).1 (mul_ne_zero nm ni) _ (pts m hm (dN.trans hNm) i)
  · intro i j
    have h := sums m hm hNm i j (nz i j)
    rw [smul_add] at h
    exact ⟨h,(ball hsmall i j).2 (mul_ne_zero nm (nz i j)) _ h⟩

end Q484.Signed


