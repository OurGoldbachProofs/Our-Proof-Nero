import Q484.Local.GreedyIndex

namespace Q484.Local
open Finset

variable {I : Type*} [Fintype I] (R : Finset I) (blocks : Finset (Finset I))
    (idx : I ≃ Σ g : ↥blocks ⊕ ↥R, Fin (greedyWidth R blocks g))

include idx in
theorem greedy_total :
    (∑ B : ↥blocks, B.val.card) + R.card = Fintype.card I := by
  rw [Fintype.card_congr idx, Fintype.card_sigma, Fintype.sum_sum_type]
  have hf0 (n : ℕ) : Nat.card (Fin n) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hf (n : ℕ) (t : Fintype (Fin n)) : @Fintype.card (Fin n) t = n := by
    exact (@Nat.card_eq_fintype_card (Fin n) t).symm.trans (hf0 n)
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro B _
    exact (hf B.val.card _).symm
  · calc
      R.card = ∑ _y : ↥R, (1 : ℕ) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y _
        exact (hf 1 _).symm

include idx in
theorem greedy_size (s d : ℕ) (hd : d ^ 2 ≤ s) (hr : R.card * d < Fintype.card I)
    (hl : ∀ B : ↥blocks, s ≤ B.val.card * d) :
    (blocks.card + R.card) * d ≤ 2 * Fintype.card I := by
  have hB (B : ↥blocks) : d ≤ B.val.card := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    exact Nat.le_of_mul_le_mul_right (by simpa only [pow_two] using hd.trans (hl B)) h
  have hsum : blocks.card * d ≤ ∑ B : ↥blocks, B.val.card := by
    simpa using Finset.sum_le_sum (s := (univ : Finset ↥blocks))
      (f := fun _ => d) (g := fun B => B.val.card) (fun B _ => hB B)
  have ht := greedy_total R blocks idx
  rw [Nat.add_mul]
  omega

omit [Fintype I] in
theorem greedy_width_le (s : ℕ) (hs : 0 < s)
    (hu : ∀ B : ↥blocks, B.val.card ≤ s) :
    ∀ g, greedyWidth R blocks g ≤ s := by
  rintro (B | y)
  · exact hu B
  · exact hs

include idx in
theorem greedy_rank_cost (s d : ℕ) (hd : d ^ 2 ≤ s) (hr : R.card * d < Fintype.card I)
    (hl : ∀ B : ↥blocks, s ≤ B.val.card * d) (c : ℕ) (D : Type*) [Fintype D] :
    (∑ _g : ↥blocks ⊕ ↥R, c * Fintype.card D) * d ≤
      2 * c * (Fintype.card I * Fintype.card D) := by
  have h := greedy_size R blocks idx s d hd hr hl
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_sum,
    Fintype.card_coe]
  calc
    _ = ((blocks.card + R.card) * d) * (c * Fintype.card D) := by ring
    _ ≤ (2 * Fintype.card I) * (c * Fintype.card D) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

include idx in
theorem greedy_raw_rank (s d : ℕ) (hd : d ^ 2 ≤ s) (hr : R.card * d < Fintype.card I)
    (hl : ∀ B : ↥blocks, s ≤ B.val.card * d) (c : ℕ) (D : Type*) [Fintype D]
    {J : Type*} [Fintype J] [DecidableEq J] (rows : J ≃ I × D)
    {F : Type*} [Field F] (U : Matrix J J F)
    (hu : (1 - U).rank ≤ ∑ _g : ↥blocks ⊕ ↥R, c * Fintype.card D) :
    (1 - U).rank * d ≤ 2 * c * Fintype.card J := by
  rw [Fintype.card_congr rows, Fintype.card_prod]
  exact (Nat.mul_le_mul_right d hu).trans (greedy_rank_cost R blocks idx s d hd hr hl c D)

end Q484.Local
