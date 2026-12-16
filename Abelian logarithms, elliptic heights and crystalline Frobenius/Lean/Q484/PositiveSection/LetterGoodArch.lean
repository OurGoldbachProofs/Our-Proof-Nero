import Q484.Local.CoefficientHeight

namespace Q484.PositiveSection
open NumberField Module Q484.Local

theorem letterGoodArch {F I D₀ S : Type} [Field F] [NumberField F]
    (raw : S → Matrix (I × D₀) (I × D₀) F)
    (bad : InfinitePlace F → Finset I)
    (C R r : ℝ) (D J : ℕ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hr : 0 < r)
    (rowHeight rad : InfinitePlace F → I → ℝ)
    (hraw : ∀ (l : InfinitePlace F) u i k s, ‖l.embedding (raw u (i,k) (i,s))‖ ≤
      C * (rowHeight l i ^ D / rad l i ^ J))
    (hgood : ∀ l i, i ∉ bad l → 0 ≤ rowHeight l i ∧ rowHeight l i ≤ R ∧ r ≤ rad l i) :
    let aMax := Real.log (max 1 (C * (R ^ D / r ^ J))) / Real.log 2
    ∃ aa : InfinitePlace F → ℝ, (∀ v, 0 ≤ aa v) ∧
      (∀ (l : InfinitePlace F) u i, i ∉ bad l → ∀ k s,
        ‖l.embedding (raw u (i,k) (i,s))‖ ≤ (2 : ℝ) ^ aa l) ∧
      (∀ v, aa v ≤ aMax) ∧ coefficientCost ∅ (fun _ => 0) aa = aMax := by
  intro aMax
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun _ => aMax, fun _ => div_nonneg (Real.log_nonneg (le_max_left _ _)) ht.le,
    ?_, fun _ => le_rfl, ?_⟩
  · intro l u i hi k s
    obtain ⟨h₀,h₁,h₂⟩ := hgood l i hi
    have he : (2 : ℝ) ^ aMax = max 1 (C * (R ^ D / r ^ J)) := by
      unfold aMax
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ ht.ne', Real.exp_log (by positivity)]
    rw [he]
    refine (hraw l u i k s).trans (le_max_of_le_right (mul_le_mul_of_nonneg_left ?_ hC))
    have hs : 0 < rad l i := hr.trans_le h₂
    gcongr
  · have hdeg : (finrank ℚ F : ℝ) ≠ 0 := by
      exact_mod_cast (show 0 < finrank ℚ F from Module.finrank_pos).ne'
    rw [coefficientCost, Finset.sum_empty, zero_add, ← Finset.sum_mul,
      ← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self hdeg, one_mul]

end Q484.PositiveSection
