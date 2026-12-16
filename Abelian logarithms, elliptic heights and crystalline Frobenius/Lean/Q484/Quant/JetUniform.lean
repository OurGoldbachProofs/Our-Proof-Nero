import Q484.Quant.Trace

namespace Q484.Quant

open Q484.Main Q484.Readout Q484.Tensor MvPolynomial Matrix Filter

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- The adjugate at the true parameter is fixed. Sum over all anchor
coordinates so the bound also handles the empty set of anchors. -/
theorem jet_uniform_bound (anchors : Finset (ι → ℤ)) (z : ι → K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ anchors, ∀ j,
      ‖((jetMatrix z).adjugate *ᵥ
        (jetMatrix (fun i => (a i : K)) *ᵥ jetDirection ι K)) j‖ ≤ C := by
  let cost := fun (a : ι → ℤ) (j : Letter ι) =>
    ‖((jetMatrix z).adjugate *ᵥ
      (jetMatrix (fun i => (a i : K)) *ᵥ jetDirection ι K)) j‖
  have hn : ∀ a j, 0 ≤ cost a j := fun _ _ => norm_nonneg _
  have hs : ∀ a, 0 ≤ ∑ j, cost a j := fun a => Finset.sum_nonneg (fun j _ => hn a j)
  refine ⟨1 + ∑ a ∈ anchors, ∑ j, cost a j,
    le_add_of_nonneg_right (Finset.sum_nonneg (fun a _ => hs a)), ?_⟩
  intro a ha j
  calc
    cost a j ≤ ∑ i, cost a i :=
      Finset.single_le_sum (f := cost a) (fun i _ => hn a i) (Finset.mem_univ j)
    _ ≤ ∑ b ∈ anchors, ∑ i, cost b i :=
      Finset.single_le_sum (f := fun b => ∑ i, cost b i) (fun b _ => hs b) ha
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-- An explicit threshold for the ten surplus bits per unit of precision. -/
theorem jet_error_absorb (k : ℕ) {C P : ℝ} (hc : 1 ≤ C)
    (hlog : Real.log (C ^ k) / (10 * Real.log 2) ≤ P) :
    (2 : ℝ) ^ (-40 * P) * C ^ k ≤ (2 : ℝ) ^ (-30 * P) := by
  have hc0 : 0 < C := by linarith
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)] at hlog
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  linarith only [hlog]

/-- The same precision threshold works for all polynomials, all anchors
in the prescribed finite set and every word of length k. -/
theorem jet_uniform_localPair [CharZero K] (k : ℕ) (anchors : Finset (ι → ℤ)) (z : ι → K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) :
    ∀ᶠ P : ℝ in atTop, ∀ a ∈ anchors, ∀ f : MvPolynomial ι ℚ,
      ‖aeval z f / aeval (fun i => (a i : K)) f‖ ≤ (2 : ℝ) ^ (-40 * P) →
      ∀ w : Fin k → Letter ι, localPair 1 ((2 : ℝ) ^ (-30 * P))
        (pureCoordinates k (jetDirection ι K) w)
        (aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w)) := by
  obtain ⟨C, hc, hbound⟩ := jet_uniform_bound anchors z
  have hc0 : 0 < C := by linarith
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (Real.log (C ^ k) / (10 * Real.log 2))] with P hp hlog
  intro a ha f hf w
  exact jetTensor_localPair k a f z w ultra le_rfl
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
    (hbound a ha) ((mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ C ^ k)).trans
      (jet_error_absorb k hc hlog))

end Q484.Quant
