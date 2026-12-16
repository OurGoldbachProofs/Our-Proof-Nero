import Mathlib

namespace Q484.Spectral

/-- Lines 4795–4801. Evaluate the retained Laurent terms at two. -/
noncomputable def dyadicTrunc (s : Finset ℤ) (c : ℤ → ℤ) (m : ℕ) : ℝ :=
  ∑ i ∈ s.filter (fun i => -(m : ℤ) ≤ i), (c i : ℝ) * (2 : ℝ) ^ i

theorem dyadicTrunc_denominator (s : Finset ℤ) (c : ℤ → ℤ) (m : ℕ) :
    ∃ n : ℤ, dyadicTrunc s c m = (n : ℝ) / 2 ^ m := by
  refine ⟨∑ i ∈ s.filter (fun i => -(m : ℤ) ≤ i),
    c i * (2 : ℤ) ^ (i + (m : ℤ)).toNat, ?_⟩
  apply (eq_div_iff (by positivity : (2 : ℝ) ^ m ≠ 0)).2
  unfold dyadicTrunc
  rw [Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : -(m : ℤ) ≤ i := (Finset.mem_filter.mp hi).2
  have he : ((i + (m : ℤ)).toNat : ℤ) = i + (m : ℤ) := by omega
  rw [mul_assoc, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    ← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_natCast (2 : ℝ) (i + (m : ℤ)).toNat, he]

/-- Line 4901. Every multiple of two lies at least one unit from one. -/
theorem dyadic_gap (q : ℕ) (hq : 0 < q) (n : ℤ) :
    1 ≤ |(1 : ℝ) - 2 ^ q * (n : ℝ)| := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have h : (1 : ℤ) ≤ |1 - 2 ^ (r + 1) * n| := by
    rw [pow_succ, mul_right_comm (2 ^ r : ℤ) 2 n]
    rcases le_or_gt ((2 : ℤ) ^ r * n) 0 with hn | hn
    · exact le_trans (by omega) (le_abs_self _)
    · exact le_trans (by omega) (neg_le_abs _)
  exact_mod_cast h

/-- Lines 4900–4901. Only the error at the distinguished entry is needed. -/
theorem rounded_ne_zero {ι : Type*} (Y G Z : ι → ℝ) (i : ι) (hi : Y i = 1)
    (q : ℕ) (hq : 0 < q) (hg : ∃ n : ℤ, G i = 2 ^ q * (n : ℝ))
    (herr : |Y i - G i - Z i| < 1) : Z ≠ 0 := by
  rintro rfl
  obtain ⟨n, hn⟩ := hg
  rw [hi, hn, Pi.zero_apply, sub_zero] at herr
  exact (dyadic_gap q hq n).not_gt herr

end Q484.Spectral
