import Mathlib

namespace Q484.JointCrystal
open Filter Topology

theorem curveBoxDeepDivision {K V E : Type*} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [NormedAddCommGroup V] [NormedSpace K V] [AddCommGroup E]
    (e : V → E) (ha : ∀ᶠ z : V × V in 𝓝 0, e (z.1 + z.2) = e z.1 + e z.2)
    (S : Set V) (hS : S ∈ 𝓝 0) :
    ∀ᶠ x : V in 𝓝 0, ∀ N : ℕ, ‖(N : K)‖ = 1 →
      N • e ((N : K)⁻¹ • x) = e x ∧
      ∀ a : ℕ, ((a : K) / (N : K)) • x ∈ S ∧
        a • e ((N : K)⁻¹ • x) = e (((a : K) / (N : K)) • x) := by
  obtain ⟨r,hr,hadd⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨s,hs,inside⟩ := Metric.mem_nhds_iff.mp hS
  have hz : e 0 = 0 := by
    have h := ha.self_of_nhds
    simpa using h.symm
  filter_upwards [Metric.ball_mem_nhds (0 : V) (lt_min hr hs)] with x hx
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at hx
  intro N hn
  have hnz : (N : K) ≠ 0 := by intro h; simp [h] at hn
  have bound (a : ℕ) : ‖((a : K) / (N : K)) • x‖ ≤ ‖x‖ := by
    rw [norm_smul,norm_div,hn,div_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K a)
  have step (a : ℕ) : a • e ((N : K)⁻¹ • x) = e (((a : K) / (N : K)) • x) := by
    induction a with
    | zero => simp [hz]
    | succ a ih =>
      have b := bound 1
      rw [Nat.cast_one,one_div] at b
      have h : (((a : K) / (N : K)) • x, (N : K)⁻¹ • x) ∈ Metric.ball (0 : V × V) r := by
        rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
        exact max_lt ((bound a).trans_lt hx.1) (b.trans_lt hx.1)
      rw [succ_nsmul,ih,Nat.cast_succ,add_div,one_div,add_smul]
      exact (hadd h).symm
  refine ⟨by simpa [div_self hnz] using step N,fun a => ⟨inside ?_,step a⟩⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact (bound a).trans_lt hx.2

end Q484.JointCrystal
