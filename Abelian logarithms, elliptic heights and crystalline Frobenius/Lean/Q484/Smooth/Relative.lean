import Q484.Smooth.TestStation

namespace Q484.Smooth

theorem exactTest_norm_ge_one (N s m H : ℕ) [Nonempty (sliceData H m N s)] :
    1 ≤ Real.sqrt (∑ p, ‖exactTest N s m H p‖ ^ 2) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (sliceData H m N s))
  let w : sliceWords m s := fun _ => false
  let e : sliceEndpoint H m N s := (d, w)
  have h : 1 ≤ ∑ p, ‖exactTest N s m H p‖ ^ 2 := by
    calc
      1 = ‖exactTest N s m H (w, e, e)‖ ^ 2 := by simp [exactTest, e]
      _ ≤ _ := Finset.single_le_sum (f := fun p => ‖exactTest N s m H p‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (w, e, e))
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h

theorem exactTest_relative (N s m H U : ℕ) [Nonempty (sliceData H m N s)]
    (f : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s → ℂ)
    (hf : Real.sqrt (∑ p, ‖f p - exactTest N s m H p‖ ^ 2) ≤ 1 / (2 : ℝ)^(U^400)) :
    Real.sqrt (∑ p, ‖f p - exactTest N s m H p‖ ^ 2) ≤
      (1 / (2 : ℝ)^(U^400)) * Real.sqrt (∑ p, ‖exactTest N s m H p‖ ^ 2) :=
  hf.trans (le_mul_of_one_le_right (by positivity) (exactTest_norm_ge_one N s m H))

end Q484.Smooth
