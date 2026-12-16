import Q473Plus.Cad.MatrixLog

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem padic_exp_powers {X : A}
    (hx : X ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (S : Set A) (hc : IsClosed S) (hs : ∀ n : ℕ, exp X ^ n ∈ S) :
    ∀ᶠ t in 𝓝 (0 : ℚ_[p]), exp (t • X) ∈ S := by
  have hb (t : ℤ_[p]) : (t : ℚ_[p]) • X ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_smul]
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hx
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (norm_nonneg X) t.property)) hx
  have hpow (n : ℕ) : exp ((n : ℚ_[p]) • X) = exp X ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, exp_add_of_commute_of_mem_ball
        ((Commute.refl X).smul_left (n : ℚ_[p])) (hb n) hx, ih, pow_succ]
  have hcont : Continuous (fun t : ℤ_[p] => exp ((t : ℚ_[p]) • X)) := by
    apply continuous_iff_continuousAt.2
    intro t
    have hc' : Continuous (fun z : ℤ_[p] => (z : ℚ_[p]) • X) :=
      continuous_subtype_val.smul continuous_const
    exact (analyticAt_exp_of_mem_ball _ (hb t)).continuousAt.comp
      (f := fun z : ℤ_[p] => (z : ℚ_[p]) • X) hc'.continuousAt
  have hall (z : ℤ_[p]) : exp ((z : ℚ_[p]) • X) ∈ S := by
    refine closure_minimal ?_ (hc.preimage hcont) (PadicInt.denseRange_natCast z)
    rintro _ ⟨n, rfl⟩
    change exp ((n : ℚ_[p]) • X) ∈ S
    rw [hpow]
    exact hs n
  filter_upwards [Metric.ball_mem_nhds (0 : ℚ_[p]) zero_lt_one] with t ht
  exact hall ⟨t, le_of_lt (by simpa using ht)⟩

end Q473Plus.Cad
