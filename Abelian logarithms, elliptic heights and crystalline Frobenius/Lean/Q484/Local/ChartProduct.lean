import Q484.Local.ChartRadius

namespace Q484.Local

variable {R : Type*} [CommRing R]

theorem chartLeibniz (D : R →+ R)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b) (f g : R) (n : ℕ) :
    D^[n] (f * g) = ∑ k ∈ Finset.range (n+1),
      n.choose k • (D^[k] f * D^[n-k] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, leib, smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun k => (n+1).choose k •
      (D^[k] f * D^[n+1-k] g))]
    rw [Finset.sum_range_succ' (fun k => n.choose k •
      (D^[k] f * D (D^[n-k] g)))]
    rw [show (∑ k ∈ Finset.range n, n.choose (k+1) •
        (D^[k+1] f * D (D^[n-(k+1)] g))) =
        ∑ k ∈ Finset.range (n+1), n.choose (k+1) •
        (D^[k+1] f * D (D^[n-(k+1)] g)) by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
            zero_smul, add_zero]]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.choose_succ_succ, add_smul, Nat.add_sub_add_right,
        Function.iterate_succ_apply' D k f]
      by_cases h : k < n
      · rw [← Function.iterate_succ_apply' D (n-(k+1)) g,
          show (n-(k+1)).succ = n-k by omega]
      · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega), zero_smul, zero_smul]
    · simp [Function.iterate_succ_apply']

variable {K : Type*} [NormedField K] [Algebra K R]

theorem chartAbsolute {M δ : ℝ} (a : ℕ → K) (z : K) (hz : ‖z‖ < δ)
    (h : ∀ n, ‖a n‖ * δ ^ n ≤ M) :
    Summable (fun n => ‖a n * z ^ n‖) := by
  have hd := (norm_nonneg z).trans_lt hz
  have hq := div_nonneg (norm_nonneg z) hd.le
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one hq ((div_lt_one hd).mpr hz)).mul_left M)
  intro n
  rw [norm_mul, norm_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h n) (pow_nonneg hq n))
  rw [div_pow, ← mul_div_assoc, mul_right_comm]
  exact le_of_eq (mul_div_cancel_right₀ _ (pow_ne_zero _ hd.ne')).symm

theorem chartProduct [CompleteSpace K] [CharZero K]
    (D : R →+ R) (leib : ∀ a b, D (a * b) = D a * b + a * D b)
    (ev : R →ₐ[K] K) (f g : R) (z : K)
    (hf : Summable (fun n : ℕ => ‖ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n‖))
    (hg : Summable (fun n : ℕ => ‖ev (D^[n] g) * (n.factorial : K)⁻¹ * z ^ n‖)) :
    (∑' n : ℕ, ev (D^[n] (f * g)) * (n.factorial : K)⁻¹ * z ^ n) =
    (∑' n : ℕ, ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n) *
    (∑' n : ℕ, ev (D^[n] g) * (n.factorial : K)⁻¹ * z ^ n) := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
  apply tsum_congr
  intro n
  rw [chartLeibniz D leib, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfac : (n.factorial : K) =
      (n.choose k : K) * (k.factorial : K) * ((n-k).factorial : K) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd0 : ((n-k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [map_nsmul, nsmul_eq_mul, map_mul]
  have hz : z ^ n = z ^ k * z ^ (n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hz]
  field_simp
  rw [hfac]
  ring

/-- L905. Multiplication holds on the common chart disk. In particular
the convergent series preserve products used in the inverse equations. -/
theorem padicChartProduct (p : ℕ) [Fact p.Prime]
    [CompleteSpace K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    {σ : Type*} (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (X : σ → R) (w : σ → ℝ)
    (D : R →+ R) (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b)
    {B : ℝ} (hb : 0 ≤ B)
    (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B))
    (ev : R →ₐ[K] K) (hx : ∀ i, ‖ev (X i)‖ ≤ w i)
    {f g : R} {s t : ℝ} (hf : ChartBound (K := K) X w f s)
    (hg : ChartBound (K := K) X w g t)
    (z : K) (hz : ‖z‖ < 1 / (B * (p : ℝ) + 1)) :
    (∑' n : ℕ, ev (D^[n] (f * g)) * (n.factorial : K)⁻¹ * z ^ n) =
    (∑' n : ℕ, ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n) *
    (∑' n : ℕ, ev (D^[n] g) * (n.factorial : K)⁻¹ * z ^ n) := by
  have h := (padicChartRadius p ultra X w D constants leib hb dx).2 ev hx
  exact chartProduct D leib ev f g z
    (chartAbsolute (fun n => ev (D^[n] f) * (n.factorial : K)⁻¹) z hz (h f s hf z hz).2)
    (chartAbsolute (fun n => ev (D^[n] g) * (n.factorial : K)⁻¹) z hz (h g t hg z hz).2)

end Q484.Local
