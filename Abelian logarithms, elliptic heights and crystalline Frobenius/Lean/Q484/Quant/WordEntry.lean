import Q484.Quant.DiscEntryScale

namespace Q484.Quant
open Filter Q484.Scales

theorem word_entry {m D : ℕ → ℕ} (h : PaperScale m D) (a c : ℝ) :
    ∀ᶠ i in atTop,
      let digits := (m i)^15
      let entryBound := (2:ℝ)^((m i)^12)
      let modelCap := (2:ℝ)^((m i)^11)
      let W := (2:ℝ)^(precision a (m i) (D i) * smoothR (m i)^c)
      1 ≤ entryBound ∧ W + 2/(2:ℝ)^digits ≤ entryBound ∧ W ≤ (2:ℝ)^digits ∧
      1 ≤ modelCap ∧ modelCap + 2/(2:ℝ)^digits ≤ entryBound ∧ modelCap ≤ (2:ℝ)^digits := by
  filter_upwards [disc_entry_scale h a c, h.m_top.eventually (eventually_ge_atTop 2)]
    with i hi hm
  intro digits entryBound modelCap W
  have hm1 : 1 ≤ m i := by omega
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have hcap : 1 ≤ modelCap := one_le_pow₀ h2
  have hw : W ≤ modelCap :=
    (le_add_of_nonneg_right (show 0 ≤ 2/(2:ℝ)^((m i)^7) by positivity)).trans
      (hi.trans (pow_le_pow_right₀ h2 (Nat.pow_le_pow_right hm1 (by decide))))
  have hd : modelCap ≤ (2:ℝ)^digits :=
    pow_le_pow_right₀ h2 (Nat.pow_le_pow_right hm1 (by decide))
  have hs : 2 ≤ (2:ℝ)^digits := by
    simpa using pow_le_pow_right₀ h2 (show 1 ≤ digits from one_le_pow₀ hm1)
  have he : modelCap + 2/(2:ℝ)^digits ≤ entryBound := by
    have hstep : (m i)^11 + 1 ≤ (m i)^12 := by
      have := Nat.mul_le_mul_left ((m i)^11) hm
      have hp : 1 ≤ (m i)^11 := one_le_pow₀ hm1
      rw [pow_succ (m i) 11]
      omega
    calc
      _ ≤ modelCap + modelCap := add_le_add le_rfl
        (((div_le_one (by positivity)).mpr hs).trans hcap)
      _ = (2:ℝ)^((m i)^11+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := pow_le_pow_right₀ h2 hstep
  exact ⟨one_le_pow₀ h2, (add_le_add hw le_rfl).trans he, hw.trans hd, hcap, he, hd⟩

end Q484.Quant
