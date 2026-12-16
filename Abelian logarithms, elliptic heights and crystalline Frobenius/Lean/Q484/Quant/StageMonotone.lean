import Q484.Quant.PowerLevel

namespace Q484.Quant
open Filter

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {d u : ℕ} {E : ℝ} {z : ι → K}

theorem QuantitativeInput.powerStage_monotone (x : QuantitativeInput d u E z)
    (hd : 0 < d) (hu : 0 < u) {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ n in atTop, MonotoneOn (x.powerStage A n) (Set.Iio u) ∧
      (∀ j < u, x.powerStage A n j ≤ x.powerStage A n (u - 1)) ∧
      4 ≤ x.powerStage A n 0 := by
  have hk : 1 ≤ ((Fintype.card ι * d : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι * d from Nat.mul_pos Fintype.card_pos hd)
  have hb : 1 ≤ (1 + x.θ) * ((Fintype.card ι * d : ℕ) : ℝ) + x.ε :=
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right x.ht.le) hk).trans
      (le_add_of_nonneg_right x.he.le)
  filter_upwards [(x.powerStage_tendsto (zero_lt_one.trans_le hA) hu).eventually
    (eventually_ge_atTop 4)] with n hn
  have hh : ∀ j < u, 4 ≤ x.powerStage A n j ∧
      ∀ i ≤ j, x.powerStage A n i ≤ x.powerStage A n j := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨hn, fun i hi => by rw [Nat.eq_zero_of_le_zero hi]⟩
    | succ j ih =>
      intro hj
      obtain ⟨h4, hprev⟩ := ih (by omega)
      have hc : 1 ≤ ((u - (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ u - (j + 1) by omega)
      have hs : x.powerStage A n j ≤ x.powerStage A n (j+1) := by
        have he := Real.rpow_le_rpow_of_exponent_le
          (show 1 ≤ x.powerStage A n j by linarith)
          (one_le_mul_of_one_le_of_one_le hb hc)
        rw [Real.rpow_one] at he
        rw [powerStage]
        exact he
      refine ⟨h4.trans hs, ?_⟩
      intro i hi
      rcases hi.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hprev i (by omega)).trans hs
  exact ⟨fun _ _ _ hj hij => (hh _ hj).2 _ hij,
    fun j hj => (hh (u - 1) (by omega)).2 j (by omega), hn⟩

end Q484.Quant
