import Q484.Smooth.Retained

namespace Q484.Smooth

variable {s : ℕ}

/-- Equal words determine equal prefixes, starting with the empty prefix. -/
theorem retainedPrefix {a b : Fin (2^s)} (h : retainedBit a = retainedBit b)
    (j : ℕ) (hj : j ≤ s) :
    a.val / 2^(s-j) = b.val / 2^(s-j) := by
  induction j with
  | zero =>
    simp only [Nat.sub_zero, Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt]
  | succ j ih =>
    have hp := ih (by omega)
    have he : s - j = s - (j + 1) + 1 := by omega
    rw [he, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hp
    have hb := congrFun h ⟨j, hj⟩
    change (if a.val / 2^(s-(j+1)) % 2 = 0 then false else true) =
      (if b.val / 2^(s-(j+1)) % 2 = 0 then false else true) at hb
    split at hb <;> split at hb <;> first | contradiction | omega

theorem retainedBit_injective : Function.Injective (retainedBit (s := s)) := by
  intro a b h
  apply Fin.ext
  simpa using retainedPrefix h s le_rfl

theorem retainedBit_bijective : Function.Bijective (retainedBit (s := s)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨retainedBit_injective, by simp [Fintype.card_fun]⟩

noncomputable def retainedBitEquiv (s : ℕ) : Fin (2^s) ≃ (Fin s → Bool) :=
  Equiv.ofBijective retainedBit retainedBit_bijective

end Q484.Smooth
