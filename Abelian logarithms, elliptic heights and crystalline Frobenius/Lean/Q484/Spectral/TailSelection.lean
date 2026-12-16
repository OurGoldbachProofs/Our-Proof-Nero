import Q484.Spectral.Tail

namespace Q484.Spectral
open Filter

/-- Pick a single assignment using a bound on the total square energy. -/
theorem select_square_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ w, f w ^ 2 ≤ (Fintype.card Ω : ℝ) * B ^ 2) :
    ∃ w, f w ≤ B := by
  by_contra! bad
  have strict : (∑ _w : Ω, B ^ 2) < ∑ w, f w ^ 2 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro w _
    exact pow_lt_pow_left₀ (bad w) hB (by decide)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at strict
  exact (not_lt_of_ge h) strict

/-- At the explicit threshold r^R ≤ 2^(-K-C/2) the estimate is uniform in N. -/
theorem tail_rate_bound (R N : ℕ) (A C K r : ℝ) (hr : 0 ≤ r)
    (hA : A ≤ C * N) (hR : r ^ R ≤ (2 : ℝ) ^ (-K - C / 2)) :
    (2 : ℝ) ^ (A / 2) * r ^ (R * N) ≤ (2 : ℝ) ^ (-K * N) := by
  rw [pow_mul]
  calc
    _ ≤ (2 : ℝ) ^ (A / 2) * ((2 : ℝ) ^ (-K - C / 2)) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hr _) hR N) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith

/-- Appendix B, lines 5183–5189. For every target exponent K, all sufficiently
large R work for every N and every finite nonempty randomization space. -/
theorem select_binomial_tail (ε l C K : ℝ) (hε : 0 ≤ ε)
    (hr : (2 : ℝ) ^ (-l) * (1 + 3 * ε) < 1) :
    ∀ᶠ R : ℕ in atTop, ∀ (N : ℕ) (A : ℝ), A ≤ C * N →
      ∀ (Ω : Type*) [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ),
      (∑ w, f w ^ 2) ≤ (Fintype.card Ω : ℝ) *
        ((2 : ℝ) ^ (A / 2) *
          ∑ j ∈ (Finset.range (R * N + 1)).filter (fun j : ℕ => l * (R * N : ℕ) < (j : ℝ)),
            ((R * N).choose j : ℝ) * ε ^ j * (1 + ε) ^ (R * N - j)) ^ 2 →
      ∃ w, f w ≤ (2 : ℝ) ^ (-K * N) := by
  have hp : 0 ≤ (2 : ℝ) ^ (-l) * (1 + 3 * ε) := by positivity
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hp hr).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 2 ^ (-K - C / 2)))] with R hR
  intro N A hA Ω inst ne f h
  obtain ⟨w, hw⟩ := select_square_bound f (by positivity) h
  exact ⟨w, hw.trans ((mul_le_mul_of_nonneg_left
    (weighted_binomial_tail (R * N) ε l hε) (by positivity : 0 ≤ (2 : ℝ) ^ (A / 2))).trans
      (tail_rate_bound R N A C K _ hp hA (le_of_lt hR)))⟩

end Q484.Spectral
