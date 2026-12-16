import Q484.Stopping.TargetRegisterLabel
namespace Q484.Stopping
open Q484.Main
open scoped Classical

theorem target_register_count {k n m N H a U : ℕ} [NeZero N]
    {σ X : Type} [Fintype X] (full : Finset σ)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)) [Fintype S]
    (e : X ≃ Fin H × (↥full → Fin m × Multiplicative S))
    (hS : S.index = m)
    (ha : a = Fintype.card (Fin 1 × Letter (Fin n)) ^ k * full.card)
    (hdim : Fintype.card X ≤ 2^(U/2)) :
    Fintype.card X = H*N^a ∧ H*N^a ≤ 2^(U/2) := by
  classical
  simp only [Fintype.card_prod, Fintype.card_fin] at ha
  have hc := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_coe, target_register_label S hS, ← pow_mul, ← ha] at hc
  exact ⟨hc, hc ▸ hdim⟩
end Q484.Stopping
#print axioms Q484.Stopping.target_register_count


