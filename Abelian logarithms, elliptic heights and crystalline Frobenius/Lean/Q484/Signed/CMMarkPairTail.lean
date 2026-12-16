import Q484.Signed.CMMarkPair
import Q484.Signed.CMMarkMixedTaylor

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal Filter

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {A : ℝ}

theorem cm_mark_pair_tail (ξ η : MarkIndex I J) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (U : ℕ → ℕ → F) (w : F) (k : ℕ) (L : Finset (ℕ × ℕ)) (m : ℕ)
    (hL : ∀ t ∉ L, m ≤ t.1 + t.2) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hη : ‖x (.inl η)‖ ≤ R (.inl η) * (1/2))
    (hA : 0 ≤ A) (hd' : ∀ i j, ‖σ (U i j)‖ ≤ A^(i+j))
    (hw : ‖σ w‖ * A * (p : ℝ) * R (.inl ξ) ≤ 1) (hs : A * (p : ℝ) * R (.inl η) ≤ 1) :
    let f := fun t : ℕ × ℕ =>
      σ (cmMarkMixedTaylor U w k t.1 t.2) * (x (.inl ξ)^t.1 * x (.inl η)^t.2)
    Summable f ∧ ‖∑' t, f t‖ ≤ (A * (p : ℝ))^k ∧
      ‖∑ t ∈ L, f t‖ ≤ (A * (p : ℝ))^k ∧
      ‖(∑' t, f t) - ∑ t ∈ L, f t‖ ≤ (A * (p : ℝ))^k * (1/2 : ℝ)^m := by
  intro f
  have bound (t : ℕ × ℕ) :
      ‖f t‖ ≤ (A * (p : ℝ))^k * (1/2 : ℝ)^(t.1+t.2) := by
    simp only [f, norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hξ t.1)
        (pow_le_pow_left₀ (norm_nonneg _) hη t.2) (by positivity)
        (pow_nonneg ((norm_nonneg _).trans hξ) _)) (norm_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (cm_mark_mixed_taylor_norm p σ U w k t.1 t.2 hA (hR _) (hR _) hd' hw hs) (by positivity))
    exact le_of_eq (by simp only [pow_add, mul_pow]; ring)
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hh := hg.mul_of_nonneg hg (fun n => by positivity) (fun n => by positivity)
  have conv : Summable f := by
    apply Summable.of_norm_bounded (hh.mul_left ((A * (p : ℝ))^k))
    intro t
    simpa only [pow_add] using bound t
  have part (s : Finset (ℕ × ℕ)) : ‖∑ t ∈ s, f t‖ ≤ (A * (p : ℝ))^k := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro t _
    exact (bound t).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  refine ⟨conv, le_of_tendsto conv.hasSum.norm (Eventually.of_forall part), part L, ?_⟩
  have lim : Tendsto (fun s : Finset (ℕ × ℕ) => ∑ t ∈ s, f t) atTop (nhds (∑' t, f t)) :=
    conv.hasSum
  apply le_of_tendsto (lim.sub_const (∑ t ∈ L, f t)).norm
  filter_upwards [eventually_ge_atTop L] with s hl
  change ‖(∑ t ∈ s, f t) - ∑ t ∈ L, f t‖ ≤ _
  rw [← Finset.sum_sdiff_eq_sub hl]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro t ht
  exact (bound t).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hL t (Finset.mem_sdiff.mp ht).2))
    (by positivity))

end Q484.Signed
