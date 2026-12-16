import Q484.Compression.ChainOutput
import Q484.Smooth.RoundBudget

namespace Q484.Smooth

open Q484.Compression

/-- Rounding in the original bases, lines 529–534. Charge each word
    its coefficient norm as the last factor of the chain bound. -/
theorem stationCost_le {L : Type*} (n U M : ℕ) (B : ℝ) (terms : List (ℂ × List L))
    (hn : n ≤ 2 ^ U) (hB : 0 ≤ B) (hBM : B ≤ 2 ^ M)
    (ht : terms.length ≤ 2 ^ U)
    (hw : ∀ t ∈ terms, ‖t.1‖ ≤ 1 ∧ t.2.length ≤ U) :
    stationCost n B terms ≤ 2 ^ (U + (U * U + U + M * U)) := by
  rw [pow_add]
  refine le_trans (b := (terms.length : ℝ) * 2 ^ (U * U + U + M * U)) ?_
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity))
  clear ht
  unfold stationCost
  induction terms with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨hc, hl⟩ := hw t (by simp)
    have h := roundedChain_budget (δ := ‖t.1‖) (P := 0) hn hl hB hBM (by simpa using hc)
    rw [pow_zero, div_one, mul_comm _ ‖t.1‖] at h
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add ts.length 1, Nat.cast_one,
      add_mul, one_mul, add_comm ((ts.length : ℝ) * _)]
    exact add_le_add h (ih (fun z hz => hw z (List.mem_cons_of_mem _ hz)))

end Q484.Smooth
