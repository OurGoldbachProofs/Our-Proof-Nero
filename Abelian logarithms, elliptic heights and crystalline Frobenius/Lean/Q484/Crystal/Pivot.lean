import Q484.Crystal.Unipotent

namespace Q484.Crystal

/-- Of the four candidate corrections, the two with s = 0 already suffice. -/
theorem shearPivot (a b c d : ℂ) (h : a * d - b * c = 1) :
    ∃ t : ℂ, (t = 0 ∨ t = 1) ∧
      1 / (2 * (1 + ‖a‖ + ‖b‖)) ≤ ‖c + d * t‖ := by
  let m := max ‖c‖ ‖c + d‖
  have hc : ‖c‖ ≤ m := le_max_left _ _
  have hd : ‖d‖ ≤ m + m := by
    calc
      ‖d‖ = ‖(c + d) - c‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (le_max_right _ _) hc)
  have hm : 0 ≤ m := (norm_nonneg _).trans hc
  have he : 1 / (2 * (1 + ‖a‖ + ‖b‖)) ≤ m := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + ‖a‖ + ‖b‖))).2
    calc
      (1 : ℝ) = ‖a * d - b * c‖ := by rw [h, norm_one]
      _ ≤ ‖a * d‖ + ‖b * c‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * (m + m) + ‖b‖ * m := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg b) hm]
  rcases le_total ‖c‖ ‖c + d‖ with hl | hl
  · exact ⟨1, Or.inr rfl, by simpa [m, max_eq_right hl] using he⟩
  · exact ⟨0, Or.inl rfl, by simpa [m, max_eq_left hl] using he⟩

noncomputable def shearSize (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  1 + ‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖

private theorem explicitTriple (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : A.det = 1) (hc : A 1 0 ≠ 0) :
    upperShear ((A 0 0 - 1) / A 1 0) * lowerShear (A 1 0) *
      upperShear ((A 1 1 - 1) / A 1 0) = A := by
  rw [Matrix.det_fin_two] at h
  have hx : 1 + (A 0 0 - 1) / A 1 0 * A 1 0 = A 0 0 := by
    rw [div_mul_cancel₀ _ hc]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [upperShear, lowerShear, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [hx, div_mul_cancel₀ _ hc]
  all_goals
    field_simp
    <;> first | ring1 | linear_combination h | linear_combination -h

theorem fiveShears_bounded (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det = 1) :
    ∃ z : Fin 5 → ℂ, fiveShears z = A ∧ ∀ i, ‖z i‖ ≤ 2 * shearSize A ^ 2 := by
  obtain ⟨t, ht, hp⟩ := shearPivot (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    (by simpa only [Matrix.det_fin_two] using h)
  let B := A * lowerShear t
  have ht' : ‖t‖ ≤ 1 := by rcases ht with rfl | rfl <;> simp
  have hB : B.det = 1 := by
    unfold B
    rw [Matrix.det_mul, h]
    simp [Matrix.det_fin_two, lowerShear]
  have hcol (i : Fin 2) : B i 0 = A i 0 + A i 1 * t := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_two, lowerShear]
  have hnorm (i : Fin 2) : ‖B i 0‖ ≤ ‖A i 0‖ + ‖A i 1‖ := by
    rw [hcol]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) ht')
  rw [← hcol 1] at hp
  have hc : 0 < ‖B 1 0‖ := lt_of_lt_of_le (by positivity) hp
  have hs : 1 ≤ shearSize A := by
    unfold shearSize
    linarith [norm_nonneg (A 0 0), norm_nonneg (A 0 1),
      norm_nonneg (A 1 0), norm_nonneg (A 1 1)]
  have hs' : shearSize A ≤ 2 * shearSize A ^ 2 := by nlinarith
  have hr (w : ℂ) (hw : ‖w‖ + 1 ≤ shearSize A) :
      ‖(w - 1) / B 1 0‖ ≤ 2 * shearSize A ^ 2 := by
    have hi : 1 / ‖B 1 0‖ ≤ 2 * shearSize A := by
      apply (div_le_iff₀ hc).2
      have he := (div_le_iff₀ (by positivity :
        0 < 2 * (1 + ‖A 0 0‖ + ‖A 0 1‖))).1 hp
      rw [mul_comm] at he
      exact he.trans (mul_le_mul_of_nonneg_right (by
        unfold shearSize
        linarith [norm_nonneg (A 1 0), norm_nonneg (A 1 1)]) hc.le)
    rw [norm_div, div_eq_mul_one_div]
    have hn := norm_sub_le w (1 : ℂ)
    rw [norm_one] at hn
    exact (mul_le_mul (hn.trans hw) hi (by positivity) (by linarith)).trans
      (le_of_eq (by ring))
  have ha := hr (B 0 0) (by
    unfold shearSize
    linarith [hnorm 0, norm_nonneg (A 1 0), norm_nonneg (A 1 1)])
  have hd := hr (B 1 1) (by
    have he : B 1 1 = A 1 1 := by
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, lowerShear]
    rw [he]
    unfold shearSize
    linarith [norm_nonneg (A 0 0), norm_nonneg (A 0 1), norm_nonneg (A 1 0)])
  have hb : ‖B 1 0‖ ≤ 2 * shearSize A ^ 2 := by
    apply le_trans _ hs'
    unfold shearSize
    linarith [hnorm 1, norm_nonneg (A 0 0), norm_nonneg (A 0 1)]
  refine ⟨![(B 0 0 - 1) / B 1 0, B 1 0, (B 1 1 - 1) / B 1 0, -t, 0], ?_, ?_⟩
  · have hu : upperShear (0 : ℂ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upperShear, Matrix.one_apply]
    have hl : lowerShear t * lowerShear (-t) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lowerShear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    change upperShear ((B 0 0 - 1) / B 1 0) * lowerShear (B 1 0) *
      upperShear ((B 1 1 - 1) / B 1 0) * lowerShear (-t) * upperShear 0 = A
    rw [explicitTriple B hB (norm_pos_iff.mp hc), hu, mul_one]
    unfold B
    rw [mul_assoc, hl, mul_one]
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
    · change ‖-t‖ ≤ _
      rw [norm_neg]
      exact ht'.trans (hs.trans hs')
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      positivity

end Q484.Crystal
