import Q484.Spectral.ATG

namespace Q484.Spectral

/-- The three words are the station bits, the input word and the output
word. Both endpoints also have an independent data slot. -/
abbrev ChainEntries (s d t : ℕ) :=
  Fin t → ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d))

theorem chainEntries_card (s d t : ℕ) :
    Fintype.card (ChainEntries s d t) = ((2 ^ s)^3 * d^2)^t := by
  simp [ChainEntries, Fintype.card_fun]

noncomputable def identityPower (s d t : ℕ) (x : ChainEntries s d t) : ℝ := by
  classical
  exact if ∀ k, (∀ j, (x k).1 j = (x k).1 0) ∧
    (∀ j, (x k).2 j = (x k).2 0) then 1 else 0

theorem identityPower_slice (s d t : ℕ) (x : ChainEntries s d t) :
    identityPower s d t x = 1 ↔
      ∀ k, (x k).1 1 = (x k).1 0 ∧ (x k).1 2 = (x k).1 0 ∧
        (x k).2 1 = (x k).2 0 := by
  unfold identityPower
  split
  · rename_i h
    exact iff_of_true rfl (fun k => ⟨(h k).1 1, (h k).1 2, (h k).2 1⟩)
  · rename_i h
    refine iff_of_false zero_ne_one (fun hx => h fun k => ?_)
    constructor
    · intro j
      fin_cases j
      · rfl
      · exact (hx k).1
      · exact (hx k).2.1
    · intro j
      fin_cases j
      · rfl
      · exact (hx k).2.2

theorem identityPower_frob (s d t : ℕ) (hd : 0 < d) :
    1 ≤ frob (identityPower s d t) := by
  let x : ChainEntries s d t := fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)
  have hx : identityPower s d t x = 1 :=
    (identityPower_slice _ _ _ x).mpr fun _ => ⟨rfl, rfl, rfl⟩
  unfold frob
  rw [Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have h := Finset.single_le_sum (f := fun y => (identityPower s d t y)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  rw [hx] at h
  exact h

theorem log_chainEntries (s d t : ℕ) (hd : 0 < d) :
    Real.log (Fintype.card (ChainEntries s d t)) / Real.log 2 =
      t * (3 * (s : ℝ) + 2 * (Real.log d / Real.log 2)) := by
  rw [chainEntries_card]
  push_cast
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  <;> ring

end Q484.Spectral
