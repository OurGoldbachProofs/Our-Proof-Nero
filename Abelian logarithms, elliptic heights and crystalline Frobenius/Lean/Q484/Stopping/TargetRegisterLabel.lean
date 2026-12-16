import Q484.Stopping.IndexCard
import Q484.Main.Orbit

namespace Q484.Stopping
open Q484.Main

theorem target_register_label {k n m N : ℕ} [NeZero N]
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)) [Fintype S]
    (hS : S.index = m) :
    m * Fintype.card (Multiplicative S) =
      N^(Fintype.card (Fin 1 × Letter (Fin n)) ^ k) := by
  rw [← index_card_multiplicative S m hS, Fintype.card_congr (Multiplicative.toAdd :
    Multiplicative ((Fin k → Letter (Fin n)) → ZMod N) ≃
      ((Fin k → Letter (Fin n)) → ZMod N))]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, one_mul]

end Q484.Stopping
