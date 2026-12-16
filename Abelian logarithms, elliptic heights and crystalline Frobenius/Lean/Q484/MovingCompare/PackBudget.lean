import Q484.Tensor.PackedSystems

namespace Q484.MovingCompare
open Q484.Tensor Q484.Spectral Real

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

theorem pack_budget {s d U A I H ρ : ℕ}
    (ha : 0 < A) (hi : 0 < I) (hh : 0 < H) (hd : 0 < d)
    (hu : 2 ≤ U) (hs : s + 1 ≤ U)
    (hc : A * I ≤ 2^U)
    (vol : (A : ℝ)*I*H ≤ 2^s*d*(1+1/(U : ℝ)^200))
    (gain : 7 * log 2 + 600 * log U ≤
      (s : ℝ)*log 2 - log A - 2*log H)
    (rank : (ρ : ℝ) ≤ (A : ℝ)*I*H*((U : ℝ)^500)⁻¹) :
    ∃ c h : ℝ, ∃ r : ℕ, 0 < r ∧ c ≤ U ∧
      ((r*I : ℕ) : ℝ) ≤ exp (c*log 2) ∧
      ((packingBound A r s * H : ℕ) : ℝ) ≤ exp (h*log 2) ∧
      (ρ : ℝ) ≤ ((r*I : ℕ) : ℝ)*((packingBound A r s * H : ℕ) : ℝ)*((U : ℝ)^500)⁻¹ ∧
      c+h ≤ (s : ℝ) + log d/log 2 + ((U : ℝ)^100)⁻¹ ∧
      1 ≤ (s : ℝ) - 2*h := by
  have hr := packingRepeat_pos A U
  have hb := packingHeight_pos (U := U) s ha
  refine ⟨logb 2 ((packingRepeat A U : ℝ) * I),
    logb 2 ((packingBound A (packingRepeat A U) s : ℝ) * H),
    packingRepeat A U, hr, packed_repeat_cost ha hi hc, ?_, ?_, ?_, ?_,
    packedGap A H U s ha hh (by omega) (by omega) gain⟩
  · simpa only [Nat.cast_mul] using (packed_axis (Nat.mul_pos hr hi)).2
  · simpa only [Nat.cast_mul] using (packed_axis (Nat.mul_pos hb hh)).2
  · simpa only [Fintype.card_prod, Fintype.card_fin] using
      packedRank (Fin I) (Fin H) (A := A) (s := s) (ρ := ρ) hr (Nat.cast_nonneg U)
        (by simpa only [Fintype.card_fin] using rank)
  · simpa only [packingRepeat, logb, one_div] using packedVolume A I H s d U ha hi hh hd hu hs vol

end Q484.MovingCompare
