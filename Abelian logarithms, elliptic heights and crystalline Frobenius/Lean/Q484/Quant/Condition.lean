import Q484.Stopping.Labels

namespace Q484.Quant

/-- Every input to the uniform estimate is bounded by the final stage. -/
theorem stage_le_final {y : ℕ → ℝ} {c : ℝ} {u : ℕ} (hc : 1 ≤ c)
    (hy : 1 ≤ y 0)
    (step : ∀ j, 1 ≤ j → j < u → y j = (y (j - 1)) ^ (c * ((u - j : ℕ) : ℝ)))
    {j : ℕ} (hj : j < u) : 1 ≤ y j ∧ y j ≤ y (u - 1) := by
  have aux (i : ℕ) (hi : i < u) : 1 ≤ y i ∧ ∀ s ≤ i, y s ≤ y i := by
    induction i with
    | zero =>
      refine ⟨hy, ?_⟩
      intro s hs
      simp [Nat.eq_zero_of_le_zero hs]
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 : (1 : ℝ) ≤ ((u - (i + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ u - (i + 1) by omega)
      have h4 : y i ≤ y (i + 1) := by
        rw [step (i + 1) (by omega) hi, Nat.add_sub_cancel]
        simpa using Real.rpow_le_rpow_of_exponent_le h1 (one_le_mul_of_one_le_of_one_le hc h3)
      refine ⟨h1.trans h4, ?_⟩
      intro s hs
      rcases Nat.eq_or_lt_of_le hs with he | hl
      · rw [he]
      · exact (h2 s (by omega)).trans h4
  exact ⟨(aux j hj).1, (aux (u - 1) (by omega)).2 j (by omega)⟩

/-- One K works simultaneously for all stages through u. Logs are natural. -/
theorem uniform_stage_scale (b u : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, j ≤ u → ∀ Y y L : ℝ,
      0 ≤ y → y ≤ Y → 0 < L → Real.log L ≤ 3 * y →
      L ^ (2 * b) ≤ (((2 : ℝ) ^ (K * Y)) ^ (1 / (100 : ℝ) ^ j)) ^ ((1 : ℝ) / 20) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨120 * ((b : ℝ) + 1) * 100 ^ u / Real.log 2, by positivity, ?_⟩
  intro j hj Y y L hy hY hL hl
  have hp : (100 : ℝ) ^ j ≤ 100 ^ u := pow_le_pow_right₀ (by norm_num) hj
  have hY0 := hy.trans hY
  apply (Real.log_le_log_iff (pow_pos hL _)
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos
      (by norm_num : (0 : ℝ) < 2) _) _) _)).mp
  rw [Real.log_pow, Real.log_rpow (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos
      (by norm_num : (0 : ℝ) < 2) _) _),
    Real.log_rpow (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  push_cast
  calc
    _ ≤ 2 * (b : ℝ) * (3 * Y) :=
      mul_le_mul_of_nonneg_left (hl.trans (by linarith)) (by positivity)
    _ ≤ 6 * ((b : ℝ) + 1) * Y := by linarith
    _ ≤ 6 * ((b : ℝ) + 1) * Y * (100 : ℝ) ^ u / (100 : ℝ) ^ j :=
      (le_div_iff₀ (by positivity : 0 < (100 : ℝ) ^ j)).mpr
        (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = _ := by field_simp; ring

/-- The exact strict inequality required by Stopping.lattice_avoidance. -/
theorem prime_pool_dominates {L b : ℕ} {M : ℝ} (pool : Finset ℕ)
    (hL : 2 ≤ L) (hM : 1 ≤ M)
    (hscale : (L : ℝ) ^ (2 * b) ≤ M ^ ((1 : ℝ) / 20))
    (hpool : M ^ ((9 : ℝ) / 10) < pool.card) :
    (2 * L) ^ b < pool.card := by
  have hc : (2 * L) ^ b ≤ L ^ (2 * b) := by
    rw [pow_mul, sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right L hL) _
  have hd := hscale.trans (Real.rpow_le_rpow_of_exponent_le hM
    (by norm_num : (1 : ℝ) / 20 ≤ 9 / 10))
  exact hc.trans_lt (by exact_mod_cast hd.trans_lt hpool)

/-- The total close-neighbour cost has exponent 1/4. -/
theorem close_label_cost (κ : Type*) [Fintype κ] [DecidableEq κ]
    {L : ℕ} {M B C : ℝ} (hL : 2 ≤ L) (hM : 0 < M)
    (hscale : (L : ℝ) ^ (2 * Fintype.card κ) ≤ M ^ ((1 : ℝ) / 20))
    (hC : 0 ≤ C) (hB : B ≤ C * M ^ ((1 : ℝ) / 5)) :
    ((Stopping.frequencyLabels κ L).card : ℝ) * B ≤ C * M ^ ((1 : ℝ) / 4) := by
  have hc : (Stopping.frequencyLabels κ L).card ≤ L ^ (2 * Fintype.card κ) := by
    refine (Stopping.frequencyLabels_card κ L).trans ?_
    rw [pow_mul, sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right L hL) _
  have he : ((Stopping.frequencyLabels κ L).card : ℝ) ≤ M ^ ((1 : ℝ) / 20) :=
    le_trans (by exact_mod_cast hc) hscale
  calc
    _ ≤ M ^ ((1 : ℝ) / 20) * (C * M ^ ((1 : ℝ) / 5)) :=
      mul_le_mul_of_nonneg_left hB (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right he (by positivity))
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hM]
      norm_num

/-- The label term in conditioned sampling, for m at or above this stage. -/
theorem conditioned_label_budget (κ : Type*) [Fintype κ] [DecidableEq κ]
    {L m : ℕ} {M B C : ℝ} (hL : 2 ≤ L) (hM : 1 ≤ M) (hm : M ≤ m)
    (hscale : (L : ℝ) ^ (2 * Fintype.card κ) ≤ M ^ ((1 : ℝ) / 20))
    (hC : 0 ≤ C) (hB : B ≤ C * M ^ ((1 : ℝ) / 5)) (hlog : C ≤ Real.log m) :
    ((Stopping.frequencyLabels κ L).card : ℝ) * B ≤ (m : ℝ) * Real.log m := by
  have hp : M ^ ((1 : ℝ) / 4) ≤ (m : ℝ) := by
    refine le_trans ?_ hm
    simpa using Real.rpow_le_rpow_of_exponent_le hM (by norm_num : (1 : ℝ) / 4 ≤ 1)
  refine (close_label_cost κ hL (zero_lt_one.trans_le hM) hscale hC hB).trans ?_
  rw [mul_comm C]
  exact mul_le_mul hp hlog hC (by positivity)

/-- Passing from the previous threshold to the next stage leaves a margin
of at least half the previous exponent once that exponent is at least four. -/
theorem next_stage_distance {M loss : ℝ} (hM : 0 < M)
    (hlarge : 4 ≤ M ^ ((1 : ℝ) / 10))
    (hloss : loss ≤ M ^ ((1 : ℝ) / 10) / 2) :
    (2 : ℝ) ^ (loss - M ^ ((1 : ℝ) / 10)) ≤
      (2 : ℝ) ^ (-((M ^ ((1 : ℝ) / 100)) ^ (5 : ℕ))) := by
  have hs : ((M ^ ((1 : ℝ) / 100)) ^ (5 : ℕ)) ^ 2 = M ^ ((1 : ℝ) / 10) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    norm_num
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [sq_nonneg ((M ^ ((1 : ℝ) / 100)) ^ (5 : ℕ) - 2)]

end Q484.Quant
