import Q484.Mixed.Residue

namespace Q484.Readout

/-- Above the fixed multiplier, every prime permits the residue lift. -/
theorem cd_prime (c : ℕ) (hc : 0 < c) :
    ∀ ℓ : ℕ, ℓ.Prime → c + 1 ≤ ℓ → c.Coprime ℓ := by
  intro ℓ hℓ h
  apply Nat.Coprime.symm
  exact hℓ.coprime_iff_not_dvd.mpr (fun hd => Nat.not_le_of_lt h (Nat.le_of_dvd hc hd))

theorem cd_reduce {ι : Type*} {N ℓ c : ℕ} (hc : 0 < c) (hℓ : ℓ.Prime)
    (h : c + 1 ≤ ℓ) (hd : ℓ ∣ N) (u : ι → ZMod ℓ) :
    ∃ v : ι → ZMod N, (fun i => ZMod.castHom hd (ZMod ℓ) ((c • v) i)) = u := by
  letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  exact Q484.Mixed.scaled_residue_lift hd (cd_prime c hc ℓ hℓ h) u

end Q484.Readout
