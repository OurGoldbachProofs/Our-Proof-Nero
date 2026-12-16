import Q484.MovingCompare.ArithmeticInput
namespace Q484.MovingCompare
open Q484.Smooth

theorem slice_bits {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Z] {H N n l d u : ℕ}
    (e : X ≃ Fin H × Y) (f : (Fin n → Fin N) ↪ Z)
    (A : Matrix Y Z ℂ) (D : Matrix Z Y ℂ) (hda : D * A = 1)
    (data : Fin d ≃ sliceData H n N l) (hd : 0 < d) (hu : 2 ≤ u)
    (hX : Fintype.card X ≤ 2^(u/2)) :
    n*l+1 ≤ u ∧ d ≤ 2^(u/2-n*l) ∧ 3*(n*l)+2*(u/2-n*l) ≤ 2*u := by
  have hY : Fintype.card Z ≤ Fintype.card Y := by
    have h := (Matrix.rank_mul_le_left D A).trans D.rank_le_card_width
    rw [hda] at h
    simpa using h
  have hf : N^n ≤ Fintype.card Y := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using (Fintype.card_le_of_embedding f).trans hY
  have hcard : d = H * (N/2^l)^n := by
    simpa only [sliceData,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      using Fintype.card_congr data
  have hbits : 2^(n*l)*d ≤ 2^(u/2) := by
    refine le_trans ?_ hX
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,hcard,
      Nat.mul_left_comm, Nat.mul_comm n l,pow_mul,← mul_pow]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.mul_div_le N (2^l)) _).trans hf)
  have hs := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ hd).trans hbits)
  refine ⟨by omega,?_,by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(n*l) by positivity)
  rw [← pow_add,Nat.add_sub_of_le hs]
  exact hbits

end Q484.MovingCompare
