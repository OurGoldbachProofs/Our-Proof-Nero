import Q484.Stopping.JointGridInput

namespace Q484.Stopping

theorem joint_loss {κ R I X : Type} [Fintype κ] [DecidableEq κ] [Fintype R]
    [DecidableEq R] [Fintype I] [Fintype X] {m k N n H : ℕ} [NeZero N]
    (S : AddSubgroup (κ → ZMod N)) [Fintype S] (hi : S.index = m)
    (key : Fin n ≃ R × κ)
    (e : I ≃ Fin H × (R → Fin m × Multiplicative S))
    (e₀ : (X × (Fin k → Fin N)) ≃ Fin H × (R → Fin m × Multiplicative S))
    (r : ℕ) (u : ℤ) :
    H * (Fintype.card (Fin n → Fin N) * u.natAbs +
      (Fintype.card (R → Fin m × Multiplicative S) - Fintype.card (Fin n → Fin N)) * N) +
      k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
      k * (3 * 2^k) * r * N =
    Fintype.card I * (u.natAbs + k * (2^k * (k*m))) + k * (3 * 2^k) * r * N := by
  have hI := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin, joint_grid_card S hi key] at hI
  rw [joint_grid_card S hi key, Nat.sub_self, Fintype.card_congr (e₀.trans e.symm), hI]
  ring

end Q484.Stopping
