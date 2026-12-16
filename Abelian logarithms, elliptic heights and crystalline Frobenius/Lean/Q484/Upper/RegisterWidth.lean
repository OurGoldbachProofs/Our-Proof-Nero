import Q484.MovingCompare.OrbitRegisterCard
namespace Q484.Upper

theorem registerWidth {N k j H : ℕ} {W W₂ P : Type} [Fintype W] [Fintype W₂] [Fintype P]
    (idx : ((Fin k → Fin N) × (W × P)) ≃ Fin H)
    (col : ((Fin j → Fin N) × (W₂ × P)) ≃ Fin H) (hH : 0 < H) :
    Fintype.card W * N^k = Fintype.card W₂ * N^j := by
  have h := Fintype.card_congr idx
  have h' := Fintype.card_congr col
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h h'
  have hp : 0 < Fintype.card P := by
    by_contra! hz
    have : Fintype.card P = 0 := by omega
    rw [this, mul_zero, mul_zero] at h
    omega
  apply Nat.eq_of_mul_eq_mul_right hp
  calc
    _ = N^k * (Fintype.card W * Fintype.card P) := by ring
    _ = H := h
    _ = N^j * (Fintype.card W₂ * Fintype.card P) := h'.symm
    _ = _ := by ring
end Q484.Upper
