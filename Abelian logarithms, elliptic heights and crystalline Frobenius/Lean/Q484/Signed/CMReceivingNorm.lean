import Q484.Signed.CMMarkField

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal
variable {I K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [LinearOrder I]

theorem cm_receiving_norm (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi s d : I → K) (D : PairIndex I → K) (b : K)
    (R : MarkParam I (PairIndex I) → ℝ) (decay : ℝ)
    (hq : ∀ i, ‖q i‖ ≤ R (.inl (.inl (i,0))) * (2 : ℝ)^(-decay))
    (ht : ∀ i, ‖chi i - 1 / s i‖ ≤ R (.inl (.inl (i,1))) * (2 : ℝ)^(-decay))
    (hl : ∀ e : PairIndex I, ‖bernardiUpperLog g (D e * S (q e.val.1) * S (q e.val.2) /
      (d e.val.1 * d e.val.2 * S (q e.val.1 + q e.val.2)))‖ ≤ R (.inl (.inr e)) * (2 : ℝ)^(-decay))
    (htq : ∀ e : PairIndex I, R (.inl (.inl (e.val.1,1))) * ‖q e.val.2‖ ≤ R (.inl (.inr e)))
    (hbq : ∀ e : PairIndex I, ‖b‖ * R (.inl (.inl (e.val.1,0))) * ‖q e.val.2‖ ≤ R (.inl (.inr e))) :
    ∀ j, ‖cmReceivingFrame g S q chi s d D b (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-decay) := by
  rintro (⟨i,k⟩|e)
  · fin_cases k
    · exact hq i
    · exact ht i
  · apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hl e) ?_)) ?_
    · rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (ht e.val.1) (norm_nonneg _)).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (htq e) (by positivity)
    · rw [norm_mul,norm_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hq e.val.1) (norm_nonneg b)) (norm_nonneg _)).trans ?_
      rw [← mul_assoc,mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hbq e) (by positivity)

end Q484.Signed
