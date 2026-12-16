import Q484.Smooth.CharacterProduct

namespace Q484.Smooth

theorem characterShift_zero (J : ℕ) : characterShift J 0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [characterShift]
  rw [Matrix.one_apply_ne h]
  by_cases hj : j.val ≤ i.val
  · have hn : i.val - j.val ≠ 0 := Nat.sub_ne_zero_of_lt
      (lt_of_le_of_ne hj (fun he => h (Fin.ext he.symm)))
    simp only [characterShift, Matrix.of_apply, if_pos hj, zero_pow hn, zero_div]
  · simp only [characterShift, Matrix.of_apply, if_neg hj]

theorem characterShift_add (J : ℕ) (v w : ℂ) :
    characterShift J (v + w) = characterShift J v * characterShift J w := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : j.val ≤ i.val
  · rw [characterShift, Matrix.of_apply, if_pos h, ← character_convolution]
    let s := Finset.univ.filter (fun k : Fin J => j.val ≤ k.val ∧ k.val ≤ i.val)
    have hs : (∑ k ∈ s, characterShift J v i k * characterShift J w k j) =
        ∑ k, characterShift J v i k * characterShift J w k j := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hk hn
      by_cases hk' : k.val ≤ i.val
      · have hl : ¬ j.val ≤ k.val := fun le => hn (Finset.mem_filter.mpr ⟨hk, le, hk'⟩)
        simp only [characterShift, Matrix.of_apply, if_neg hl, mul_zero]
      · simp only [characterShift, Matrix.of_apply, if_neg hk', zero_mul]
    rw [← hs]
    symm
    refine Finset.sum_bij (fun k _ => k.val - j.val) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk l hl he
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hk
      obtain ⟨_, h3, h4⟩ := Finset.mem_filter.mp hl
      apply Fin.ext
      omega
    · intro n hn
      have hn' := Finset.mem_range.mp hn
      refine ⟨⟨n + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      all_goals simp only [Fin.val_mk]; omega
    · intro k hk
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hk
      simp only [characterShift, Matrix.of_apply, if_pos h1, if_pos h2,
        show i.val - j.val - (k.val - j.val) = i.val - k.val by omega]
  · rw [characterShift, Matrix.of_apply, if_neg h]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val ≤ i.val
    · have hl : ¬ j.val ≤ k.val := fun le => h (le.trans hk)
      simp only [characterShift, Matrix.of_apply, if_neg hl, mul_zero]
    · simp only [characterShift, Matrix.of_apply, if_neg hk, zero_mul]

noncomputable def characterAction (J : ℕ) (u : ℂ × ℂ) : Matrix (Fin J) (Fin J) ℂ :=
  Complex.exp u.1 • characterShift J u.2

theorem characterAction_zero (J : ℕ) : characterAction J 0 = 1 := by
  simp [characterAction, characterShift_zero]

theorem characterAction_add (J : ℕ) (u v : ℂ × ℂ) :
    characterAction J (u + v) = characterAction J u * characterAction J v := by
  simp only [characterAction, Prod.fst_add, Prod.snd_add, Complex.exp_add,
    characterShift_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (Complex.exp u.1) (Complex.exp v.1)]

end Q484.Smooth
