import Q484.Geometry.LocalNorm

open Filter Topology
namespace Q484.Main
open Q484.Geometry

variable {V G L : Type*} [NontriviallyNormedField L] [CharZero L]
    [NormedAddCommGroup V] [NormedSpace L V] [AddCommGroup G]

/-- Shrink once. Every prime-to-p denominator and every grid row
can then be treated inside the same ball of additivity. -/
theorem local_divisions (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (exp : V → G) (h0 : exp 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : V × V), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (W : Set V) (hw : W ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 (0 : V),
      (∀ t : L, ‖t‖ ≤ 1 → t • z ∈ W) ∧
      ∀ N : ℕ, ¬ p ∣ N →
        N • exp ((N : L)⁻¹ • z) = exp z ∧
        ∀ j : ℕ, exp (((j : L) / (N : L)) • z) = j • exp ((N : L)⁻¹ • z) := by
  obtain ⟨r,hr,add⟩ := Metric.eventually_nhds_iff.mp ha
  obtain ⟨s,hs,mem⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨_,_,_,integ⟩ := local_norm p L
  filter_upwards [Metric.ball_mem_nhds (0 : V) (lt_min hr hs)] with z hz
  have hsmall (t : L) (ht : ‖t‖ ≤ 1) : ‖t • z‖ < min r s := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht).trans_lt
      (by simpa [Metric.mem_ball] using hz)
  refine ⟨fun t ht => mem (by simpa [Metric.mem_ball] using (lt_min_iff.mp (hsmall t ht)).2),?_⟩
  intro N hN
  have he : ‖(N : L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN)
  have hne : (N : L) ≠ 0 := by
    intro h
    simp [h] at he
  have aux (j : ℕ) : ‖((j : L) / (N : L)) • z‖ < r := by
    have hq : ‖(j : L) / (N : L)‖ ≤ 1 := by rw [norm_div,he,div_one]; exact integ j
    exact (lt_min_iff.mp (hsmall _ hq)).1
  have hi : ‖(N : L)⁻¹ • z‖ < r := by simpa using aux 1
  have rows (j : ℕ) : exp (((j : L) / (N : L)) • z) = j • exp ((N : L)⁻¹ • z) := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [Nat.cast_succ, add_div, one_div, add_smul, succ_nsmul, ← ih]
      exact add (show dist ((((j : L) / (N : L)) • z), ((N : L)⁻¹ • z)) (0 : V × V) < r by
        rw [dist_zero_right, Prod.norm_def]
        exact max_lt (aux j) hi)
  exact ⟨by simpa only [div_self hne, one_smul] using (rows N).symm, rows⟩

end Q484.Main
