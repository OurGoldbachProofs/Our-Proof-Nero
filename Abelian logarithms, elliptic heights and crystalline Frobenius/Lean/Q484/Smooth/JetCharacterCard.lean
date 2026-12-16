import Q484.Stopping.Fourier

namespace Q484.Smooth

open Q484.Stopping

theorem jetCharacter_card {B G K : Type*} [Fintype B] [Group G] [Fintype G]
    [Field K] [CharZero K] (χ : B → G →* Kˣ) (hχ : Function.Injective χ) :
    Fintype.card B ≤ Fintype.card G := by
  classical
  let U := fun _ : B => (1 : Matrix (Fin 1) (Fin 1) K)
  have hi := fourierJet_leftInverse χ U U hχ (fun _ => Matrix.one_mul _)
  have hr := (Matrix.rank_mul_le_left (fourierJetInv χ U) (fourierJet χ U)).trans
    (fourierJetInv χ U).rank_le_card_width
  rw [hi, Matrix.rank_one] at hr
  simpa using hr

end Q484.Smooth
