import Mathlib

open Filter Asymptotics

namespace Q484.Quant

/-- The frequency exponent can be either 2akw or (1+θ)akw.
The same positive margin works for both tests. The second cost
allows u copies of log H, as required for equal sides. -/
theorem two_log_budgets {ι : Type*} {l : Filter ι}
    {frequency lam u A : ℝ} (hgap : frequency < lam)
    (hu : 0 ≤ u) (_hA : 0 < A) (hlarge : 4 * u ≤ A)
    {logD y logH first second index₁ index₂ : ι → ℝ}
    (hD : ∀ᶠ i in l, 0 ≤ logD i)
    (hy : ∀ᶠ i in l, 0 ≤ y i)
    (hH : ∀ᶠ i in l, A * logH i ≤ y i)
    (hscale : logD =o[l] y)
    (hfirst : first =o[l] logD)
    (hsecond : (fun i => second i - u * logH i) =o[l] y)
    (hidx₁ : ∀ᶠ i in l, lam * logD i ≤ index₁ i)
    (hidx₂ : ∀ᶠ i in l, y i ≤ index₂ i) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in l,
      (frequency + η) * logD i + first i ≤ index₁ i ∧
      (frequency + η) * logD i + second i ≤ index₂ i := by
  let η := (lam - frequency) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hgap)
  refine ⟨η, hη, ?_⟩
  have hfreq : (fun i => (frequency + η) * logD i) =o[l] y :=
    hscale.const_mul_left _
  filter_upwards [hD, hy, hH, hfirst.bound hη,
    hsecond.bound (by norm_num : (0 : ℝ) < 1 / 4),
    hfreq.bound (by norm_num : (0 : ℝ) < 1 / 4), hidx₁, hidx₂]
    with i hDi hyi hHi hfi hsi hci hi₁ hi₂
  simp only [Real.norm_eq_abs, abs_of_nonneg hDi, abs_of_nonneg hyi] at hfi hsi hci
  constructor
  · apply le_trans _ hi₁
    have hb := (le_abs_self _).trans hfi
    dsimp [η] at hb ⊢
    linarith only [hb]
  · have hheight : 4 * u * logH i ≤ y i := by
      rcases le_total 0 (logH i) with h | h
      · exact (mul_le_mul_of_nonneg_right hlarge h).trans hHi
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans hyi
    linarith only [hi₂, hyi, hheight, (le_abs_self _).trans hsi, (le_abs_self _).trans hci]

/-- The logarithm of a common side cost is bounded by the dimension
times the logarithm of the rectangular cost for lengths at least one. -/
theorem common_side_log {w : ℕ} (length : Fin w → ℝ)
    (hone : ∀ i, 1 ≤ length i) (j : Fin w) :
    Real.log (length j ^ w) ≤ (w : ℝ) * Real.log (∏ i, length i) := by
  have hp (i : Fin w) : 0 < length i := zero_lt_one.trans_le (hone i)
  rw [Real.log_pow, Real.log_prod (fun i _ => (hp i).ne')]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => Real.log (length i))
      (fun i _ => Real.log_nonneg (hone i)) (Finset.mem_univ j)) (by positivity)

/-- Recover the multiplicative test from its logarithmic form. -/
theorem budget_of_log {D cost index exponent : ℝ}
    (hD : 0 < D) (hc : 0 < cost) (hi : 0 < index)
    (h : exponent * Real.log D + Real.log cost ≤ Real.log index) :
    D ^ exponent * cost ≤ index := by
  have hp := Real.rpow_pos_of_pos hD exponent
  apply (Real.log_le_log_iff (mul_pos hp hc) hi).mp
  rwa [Real.log_mul hp.ne' hc.ne', Real.log_rpow hD]

end Q484.Quant
