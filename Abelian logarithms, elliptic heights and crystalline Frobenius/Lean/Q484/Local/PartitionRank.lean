import Mathlib

namespace Q484.Local

variable {K B X Y : Type*} [Field K] [Fintype B] [Fintype X] [Fintype Y]
  {H : B → Type*} [∀ b, Fintype (H b)]

/-- A sum of independently indexed factorizations factors through the
disjoint union of the inner index sets. -/
theorem partition_factor_rank (U : ∀ b, Matrix X (H b) K)
    (V : ∀ b, Matrix (H b) Y K) :
    (∑ b, U b * V b).rank ≤ ∑ b, Fintype.card (H b) := by
  let L : Matrix X (Σ b, H b) K := Matrix.of fun x j => U j.1 x j.2
  let R : Matrix (Σ b, H b) Y K := Matrix.of fun j y => V j.1 j.2 y
  have he : (∑ b, U b * V b) = L * R := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma, L, R, Matrix.of_apply]
  rw [he, ← Fintype.card_sigma]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

variable [DecidableEq B] {W : B → Type*}

/-- Section 3.4. The two coordinate enumerations may be unrelated. On
matching blocks use the local product, and elsewhere put zero. -/
def permutedBlockLoss (e : X ≃ Σ b, W b) (f : Y ≃ Σ b, W b)
    (U : ∀ b, Matrix (W b) (H b) K) (V : ∀ b, Matrix (H b) (W b) K) :
    Matrix X Y K :=
  Matrix.of fun x y =>
    if h : (f y).1 = (e x).1 then
      (U (e x).1 * V (e x).1) (e x).2 (h ▸ (f y).2)
    else 0

theorem permutedBlockLoss_rank (e : X ≃ Σ b, W b) (f : Y ≃ Σ b, W b)
    (U : ∀ b, Matrix (W b) (H b) K) (V : ∀ b, Matrix (H b) (W b) K) :
    (permutedBlockLoss e f U V).rank ≤ ∑ b, Fintype.card (H b) := by
  let L : ∀ b, Matrix X (H b) K := fun b => Matrix.of fun x j =>
    if h : (e x).1 = b then U b (h ▸ (e x).2) j else 0
  let R : ∀ b, Matrix (H b) Y K := fun b => Matrix.of fun j y =>
    if h : (f y).1 = b then V b j (h ▸ (f y).2) else 0
  have he : permutedBlockLoss e f U V = ∑ b, L b * R b := by
    ext x y
    rw [Matrix.sum_apply, Finset.sum_eq_single (e x).1]
    · by_cases h : (f y).1 = (e x).1 <;>
        simp [permutedBlockLoss, L, R, Matrix.mul_apply, h]
    · intro b _ hb
      simp [Matrix.mul_apply, L, Ne.symm hb]
    · simp
  rw [he]
  exact partition_factor_rank L R

/-- Conjugating a common correction by the row enumeration. -/
theorem partition_correction_rank [DecidableEq X] (e : X ≃ Σ b, W b)
    (U : ∀ b, Matrix (W b) (H b) K) (V : ∀ b, Matrix (H b) (W b) K) :
    (1 - (1 - permutedBlockLoss e e U V)).rank ≤ ∑ b, Fintype.card (H b) := by
  rw [sub_sub_cancel]
  exact permutedBlockLoss_rank e e U V

end Q484.Local
