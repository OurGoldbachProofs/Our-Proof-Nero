import Q484.MovingCompare.RegisterCard

namespace Q484.MovingCompare
open Q484.Tensor Q484.Compression
open scoped Classical

theorem active_card {σ D : Type} [Fintype σ] [DecidableEq σ] [Fintype D]
    {N w f : ℕ} [NeZero N] (full : Finset σ) (hf : full.card = f)
    (q : Fin w → ℕ) [∀ j, NeZero (N * q j)] (idx : ℕ) :
    let A := (↥full → D) × (↥full → AddChar (faceBox (fun j => N * q j)) ℂ)
    let I := ↥full → Fin (tileRows idx (∏ j,q j))
    Fintype.card A = (Nat.card D * N^w * (∏ j,q j))^f ∧
    Fintype.card I = (tileRows idx (∏ j,q j))^f := by
  intro A I
  constructor
  · unfold A
    rw [Fintype.card_prod,coordinate_card_A,Fintype.card_fun,Fintype.card_coe,← mul_pow,
      hf,Nat.card_eq_fintype_card,mul_assoc]
  · unfold I
    rw [coordinate_card_I,hf]

end Q484.MovingCompare
