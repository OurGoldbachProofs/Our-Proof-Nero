import Q484.Signed.CMMarkTorusUnit
import Q484.Local.Factorial

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut : ℕ}

open Filter

theorem cm_mark_torus_exp (z : K) (L : ℕ) (hz : ‖z‖ * (p : ℝ) ≤ 1/2) :
    ‖NormedSpace.exp z‖ ≤ 1 ∧
    ‖∑ n : Fin (L+1), z^n.val / (n.val.factorial : K)‖ ≤ 1 ∧
    ‖NormedSpace.exp z - ∑ n : Fin (L+1), z^n.val / (n.val.factorial : K)‖ ≤
      (1/2 : ℝ)^(L+1) := by
  let f := fun n : ℕ => z^n / (n.factorial : K)
  have he : NormedSpace.exp z = ∑' n, f n := by
    rw [NormedSpace.exp_eq_tsum K]
    apply tsum_congr
    intro n
    change (n.factorial : K)⁻¹ * z^n = z^n / (n.factorial : K)
    rw [div_eq_mul_inv, mul_comm]
  have bound (n : ℕ) : ‖f n‖ ≤ (1/2 : ℝ)^n := by
    simp only [f, div_eq_mul_inv, norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (Q484.Local.local_inverse_factorial_le p K n)
      (by positivity : 0 ≤ ‖z‖^n)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz _
  have conv : Summable f := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)) bound
  have part (s : Finset ℕ) : ‖∑ t ∈ s, f t‖ ≤ 1 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro t _
    exact (bound t).trans (pow_le_one₀ (by norm_num) (by norm_num))
  rw [he, Fin.sum_univ_eq_sum_range f (L+1)]
  refine ⟨le_of_tendsto conv.hasSum.norm (Eventually.of_forall part), part _, ?_⟩
  have lim : Tendsto (fun s : Finset ℕ => ∑ t ∈ s, f t) atTop (nhds (∑' t, f t)) :=
    conv.hasSum
  apply le_of_tendsto (lim.sub_const (∑ t ∈ Finset.range (L+1), f t)).norm
  filter_upwards [eventually_ge_atTop (Finset.range (L+1))] with s hl
  change ‖(∑ t ∈ s, f t) - ∑ t ∈ Finset.range (L+1), f t‖ ≤ _
  rw [← Finset.sum_sdiff_eq_sub hl]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro t ht
  exact (bound t).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (le_of_not_gt (fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_range.mpr h))))

theorem cm_mark_torus_unit_analytic (ξ : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ) (w : F) (L : ℕ)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hw' : ‖σ w‖ * (p : ℝ) * R (.inl ξ) ≤ 1) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 0 1
      (Matrix.of fun (_ _ : Unit) => ∑ n : Fin (L+1),
        (σ w * x (.inl ξ))^n.val / (n.val.factorial : K)) ∧
    ‖NormedSpace.exp (σ w * x (.inl ξ))‖ ≤ 1 ∧
    ‖∑ n : Fin (L+1), (σ w * x (.inl ξ))^n.val / (n.val.factorial : K)‖ ≤ 1 ∧
    ‖NormedSpace.exp (σ w * x (.inl ξ)) - ∑ n : Fin (L+1), (σ w * x (.inl ξ))^n.val / (n.val.factorial : K)‖ ≤
      (1/2 : ℝ)^(L+1) := by
  refine ⟨cm_mark_torus_unit p ξ c σ x R w L hw hf hR hξ hw', cm_mark_torus_exp p _ _ ?_⟩
  simp only [norm_mul]
  have hr := hR (.inl ξ)
  calc
    _ ≤ ‖σ w‖ * (R (.inl ξ) * (1/2)) * (p : ℝ) := by gcongr
    _ = ‖σ w‖ * (p : ℝ) * R (.inl ξ) * (1/2) := by ring
    _ ≤ _ := by linarith

theorem cm_mark_torus_pair_analytic (ξ η : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ) (w : F) (L : ℕ)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hη : ‖x (.inl η)‖ ≤ R (.inl η) * (1/2))
    (hw' : ‖σ w‖ * (p : ℝ) * R (.inl ξ) * R (.inl η) ≤ 1) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 0 1
      (Matrix.of fun (_ _ : Unit) => ∑ n : Fin (L+1),
        (σ w * x (.inl ξ) * x (.inl η))^n.val / (n.val.factorial : K)) ∧
    ‖NormedSpace.exp (σ w * x (.inl ξ) * x (.inl η))‖ ≤ 1 ∧
    ‖∑ n : Fin (L+1), (σ w * x (.inl ξ) * x (.inl η))^n.val / (n.val.factorial : K)‖ ≤ 1 ∧
    ‖NormedSpace.exp (σ w * x (.inl ξ) * x (.inl η)) - ∑ n : Fin (L+1), (σ w * x (.inl ξ) * x (.inl η))^n.val / (n.val.factorial : K)‖ ≤
      (1/2 : ℝ)^(L+1) := by
  refine ⟨cm_mark_torus_pair p ξ η c σ x R w L hw hf hR hξ hη hw', cm_mark_torus_exp p _ _ ?_⟩
  simp only [norm_mul]
  have hr := hR (.inl ξ)
  have hs := hR (.inl η)
  have hy : ‖x (.inl η)‖ ≤ R (.inl η) := hη.trans (by linarith)
  calc
    _ ≤ ‖σ w‖ * (R (.inl ξ) * (1/2)) * R (.inl η) * (p : ℝ) := by gcongr
    _ = ‖σ w‖ * (p : ℝ) * R (.inl ξ) * R (.inl η) * (1/2) := by ring
    _ ≤ _ := by linarith

end Q484.Signed
