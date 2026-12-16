import Q473Plus.Exact.ExpTailBound
import Q473Plus.Cad.MatrixLog
namespace Q473Plus.Exact
open NormedSpace Filter Topology Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [ProperSpace A] [IsUltrametricDist A]

theorem exp_local_factor (a : A) (ha : ‖a‖ ≤ 1) (x : A)
    (hx : x = (p : ℚ_[p])^2 • a)
    (sx : x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) :
    ∃ z : A, ‖z‖ ≤ ‖a‖ ∧ exp x = 1 + x * (1 + z) := by
  let f := fun j : ℕ => ((j+2).factorial : ℚ_[p])⁻¹ • (x^(j+1))
  have bound (s : Finset ℕ) : ‖∑ j ∈ s, f j‖ ≤ ‖a‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      exact max_le (by simpa only [f,hx] using exp_tail_bound (p := p) a ha j) ih
  have hs := (hasSum_nat_add_iff' 2).mpr (expSeries_hasSum_exp_of_mem_ball' x sx)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,
    Nat.factorial_one,Nat.cast_one,inv_one,pow_zero,pow_one,one_smul] at hs
  have cl := ((isCompact_closedBall (0 : A) ‖a‖).image
    (continuous_const.mul continuous_id : Continuous (fun z : A => x*z))).isClosed
  have mem : exp x - (1+x) ∈ (fun z : A => x*z) '' Metric.closedBall 0 ‖a‖ := by
    apply cl.mem_of_tendsto hs
    apply Eventually.of_forall
    intro s
    refine ⟨∑ j ∈ s, f j,by simpa [Metric.mem_closedBall] using bound s,?_⟩
    change x * (∑ j ∈ s, f j) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f,mul_smul_comm,← pow_succ']
  obtain ⟨z,hz,he⟩ := mem
  refine ⟨z,by simpa [Metric.mem_closedBall] using hz,?_⟩
  change x*z = _ at he
  rw [mul_add,mul_one,he]
  abel

theorem log_factor_near (hr : 0 < (expSeries ℚ_[p] A).radius) (U : Set A) (hu : U ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 (1 : A), ∃ y ∈ U, g - 1 = matrixLog hr g * y := by
  obtain ⟨r,hr',sub⟩ := Metric.mem_nhds_iff.mp hu
  let c := (p : ℚ_[p])^2
  have ne : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have t : Tendsto (fun g => c⁻¹ • matrixLog hr g) (𝓝 1) (𝓝 0) := by
    simpa using (matrixLog_tendsto hr).const_smul c⁻¹
  filter_upwards [exp_matrixLog hr,(matrixLog_tendsto hr).eventually
    (Metric.eball_mem_nhds _ hr),t.norm.eventually (gt_mem_nhds (by simp [hr'] :
      ‖(0 : A)‖ < min r 1))] with g hg hx ha
  obtain ⟨z,hz,e⟩ := exp_local_factor (c⁻¹ • matrixLog hr g) (lt_min_iff.mp ha).2.le
    _ (smul_inv_smul₀ ne _).symm hx
  refine ⟨1+z,sub (by simpa [Metric.mem_ball,dist_eq_norm] using hz.trans_lt (lt_min_iff.mp ha).1),?_⟩
  rw [hg] at e
  exact sub_eq_of_eq_add' e
end Q473Plus.Exact
