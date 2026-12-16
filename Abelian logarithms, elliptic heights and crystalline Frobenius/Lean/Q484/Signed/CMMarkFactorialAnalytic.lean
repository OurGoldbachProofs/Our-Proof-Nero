import Q484.Signed.CMMarkFactorialSeries

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial Filter

variable {I J F K : Type} [Field F] [NumberField F] [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {base N factor cut c : ℕ}

theorem cm_mark_factorial_layer (σ : F →+* K) (P : PowerSeries F) (z : K) {r : ℝ}
    (hz : ‖z‖ ≤ r * (1/2)) (ha : ∀ i : ℕ, ‖σ (PowerSeries.coeff i P)‖ * r^i ≤ 1)
    (i : ℕ) : ‖σ (PowerSeries.coeff i P) * z^i‖ ≤ (1/2 : ℝ)^i := by
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz i)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (ha i)

theorem cm_mark_factorial_summable (σ : F →+* K) (P : PowerSeries F) (z : K) {r : ℝ}
    (hz : ‖z‖ ≤ r * (1/2)) (ha : ∀ i : ℕ, ‖σ (PowerSeries.coeff i P)‖ * r^i ≤ 1) :
    Summable (fun i : ℕ => σ (PowerSeries.coeff i P) * z^i) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_norm_bounded
    (cm_mark_factorial_layer σ P z hz ha)

theorem cm_mark_factorial_analytic (ξ : MarkIndex I J)
    (b : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (P : PowerSeries F) (L : ℕ)
    (hP : CMFactorial base c P) (hf : c ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (ha : ∀ i : ℕ, ‖σ (PowerSeries.coeff i P)‖ * R (.inl ξ)^i ≤ 1) :
    let a := ∑' i : ℕ, σ (PowerSeries.coeff i P) * x (.inl ξ)^i
    let t := ∑ i : Fin (L+1), σ (PowerSeries.coeff i.val P) * x (.inl ξ)^i.val
    MatrixExpansion b ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 0 1
      (Matrix.of fun (_ _ : Unit) => t) ∧
      ‖a‖ ≤ 1 ∧ ‖t‖ ≤ 1 ∧ ‖a - t‖ ≤ (1/2 : ℝ)^(L+1) := by
  intro a t
  have hl := cm_mark_factorial_layer σ P _ hξ ha
  have ht : ‖t‖ ≤ 1 := by
    unfold t
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun i _ => (hl i.val).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  have he : ‖a - t‖ ≤ (1/2 : ℝ)^(L+1) := by
    unfold a t
    rw [Fin.sum_univ_eq_sum_range (fun i => σ (PowerSeries.coeff i P) * x (.inl ξ)^i)]
    have hs := (hasSum_nat_add_iff' (L+1)).mpr
      (cm_mark_factorial_summable σ P _ hξ ha).hasSum
    apply le_of_tendsto hs.tendsto_sum_nat.norm
    refine Eventually.of_forall fun m => ?_
    induction m with
    | zero => rw [Finset.sum_range_zero, norm_zero]; positivity
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
      exact (hl _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  refine ⟨cm_mark_factorial_series ξ b σ x R P L hP hf hR hξ ha, ?_, ht, he⟩
  have h := (IsUltrametricDist.norm_add_le_max (a-t) t).trans
    (max_le (he.trans (pow_le_one₀ (by norm_num) (by norm_num))) ht)
  rwa [sub_add_cancel] at h

end Q484.Signed
