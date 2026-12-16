import Q484.ChartPhysical.PaperBoxRank
import Q484.ChartPhysical.SignedApplied

namespace Q484.ChartPhysical
open Q484.Arch Q484.Smooth Q484.Readout Q484.Stopping
open scoped Classical
set_option maxHeartbeats 3000000
variable {d J N m L H bits cc bad : ℕ} {G : Type} [Fintype G] [DecidableEq G]
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)

def OriginalBox (L bits cc : ℕ) (R P T W a u v : ℝ) (A : Matrix X X ℂ)
    (U : Matrix I X ℂ) (V : Matrix X I ℂ) : Prop :=
    let size := (Fintype.card X : ℝ)
    let op := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)
    ∃ (E : Matrix X X ℂ) (D M : Matrix I I ℂ),
      U * (A-E) * V = D + M ∧
      (∀ x y, frequencyBox L ⌊R⌋₊ x ≠ frequencyBox L ⌊R⌋₊ y → D x y = 0) ∧
      M.rank * ⌊R⌋₊^31 ≤ (2*d+2*cc+2)*Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E‖ ≤ (2:ℝ)^(-P*R^T) ∧
      ‖op D‖ ≤ W ∧
      ‖op M‖ ≤ size * (size^2 * (u * (a + (1/2:ℝ)^bits) * v)) + W

theorem originalBox {R P T W a u v : ℝ} {r : ℕ}
    (hR : 0 < ⌊R⌋₊)
    (hbad : bad * ⌊R⌋₊^40 ≤ 2 * Fintype.card G)
    (hc : (r:ℝ) * R^31 ≤ (Fintype.card X:ℝ) * (2*(cc:ℝ)))
    (hε : (Fintype.card X:ℝ) * (1/2:ℝ)^bits ≤ (2:ℝ)^(-P*R^T))
    (hmain : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    {A : Matrix X X ℂ} {U : Matrix I X ℂ} {V : Matrix X I ℂ}
    (hi : U * V = 1) (hi' : V * U = 1)
    (h : BoxOutput m L H bits ⌊R⌋₊ (r + bad * (jetIndices d J).card) a u v A U V) :
    OriginalBox L bits cc R P T W a u v A U V := by
  have hdim : Fintype.card I = Fintype.card X := by
    apply le_antisymm
    · have h := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
      rwa [hi,Matrix.rank_one] at h
    · have h := (Matrix.rank_mul_le_left V U).trans (Matrix.rank_le_card_width V)
      rwa [hi',Matrix.rank_one] at h
  obtain ⟨E,D,M,he,hdiag,hr,herr,_,hD,hM⟩ := h
  rw [hdim] at hr hM
  refine ⟨E,D,M,he,hdiag,?_,herr.trans hε,hD.trans hmain,hM.trans (add_le_add le_rfl hmain)⟩
  have hpow : ⌊R⌋₊^31 ≤ ⌊R⌋₊^40 := Nat.pow_le_pow_right hR (by decide)
  have hb : bad * (jetIndices d J).card * ⌊R⌋₊^31 ≤ 2 * Fintype.card X := by
    refine (Nat.mul_le_mul_left _ hpow).trans ?_
    rw [mul_right_comm,jetIndices_card_eq,Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ hbad).trans (le_of_eq (by ring))
  have hc' : r * ⌊R⌋₊^31 ≤ Fintype.card X * (2*cc) := by
    have hf : (⌊R⌋₊ : ℝ)^31 ≤ R^31 := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp hR))) _
    exact_mod_cast (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg r)).trans hc
  have hbound : (2*d*Fintype.card X / ⌊R⌋₊^40) * ⌊R⌋₊^31 ≤ 2*d*Fintype.card X :=
    (Nat.mul_le_mul_left _ hpow).trans ((Nat.le_div_iff_mul_le (pow_pos hR _)).mp le_rfl)
  refine (Nat.mul_le_mul_right _ hr).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact (Nat.add_le_add hbound (Nat.add_le_add hc' hb)).trans (le_of_eq (by ring))

#print axioms originalBox
end Q484.ChartPhysical
