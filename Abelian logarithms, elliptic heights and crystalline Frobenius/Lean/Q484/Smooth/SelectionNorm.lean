import Q484.Smooth.StationFixed
import Q484.Compression.ProductBounds

namespace Q484.Smooth
open Q484.Compression

theorem diagonalEntryBound {I J : Type*} [DecidableEq J] {B : ℝ} (hb : 0 ≤ B)
    (P : J → Matrix I I ℂ) (h : ∀ j a b, ‖P j a b‖ ≤ B) (x y : I × J) :
    ‖Matrix.blockDiagonal P x y‖ ≤ B := by
  by_cases e : x.2 = y.2
  · simpa [Matrix.blockDiagonal, e] using h y.2 x.1 y.1
  · simp [Matrix.blockDiagonal, e, hb]

theorem blockAlphabetBound {Y R L : Type*} [DecidableEq Y] [DecidableEq R] [Fintype R]
    {N : ℕ} [NeZero N] (P : L → (R → Fin N) → Matrix Y Y ℂ)
    {B : ℝ} (hb : 1 ≤ B) (h : ∀ l j a b, ‖P l j a b‖ ≤ B)
    (l : (R → ℤ) ⊕ L) (x y : Y × (R → Fin N)) :
    ‖blockAlphabet N P l x y‖ ≤ B := by
  cases l with
  | inr s => exact diagonalEntryBound (zero_le_one.trans hb) _ (h s) x y
  | inl u =>
    simp only [blockAlphabet, Sum.elim_inl, blockShiftLetter,
      Matrix.submatrix_apply, Matrix.one_apply]
    split <;> simp [hb, zero_le_one.trans hb]

theorem passiveEntryBound {H : ℕ} {I J Y : Type*} [DecidableEq Y]
    (e : I ≃ Fin H × Y) (f : J ≃ Fin H × Y)
    (U : Matrix (Fin H) (Fin H) ℂ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i j, ‖U i j‖ ≤ B) (i : I) (j : J) :
    ‖passiveTransport e f U i j‖ ≤ B := by
  change ‖U (e i).1 (f j).1 * (1 : Matrix Y Y ℂ) (e i).2 (f j).2‖ ≤ B
  rw [Matrix.one_apply]
  split <;> simp [hb,h]

theorem passiveAlphabetBound {H : ℕ} {I J Y : Type*} [DecidableEq Y] [Fintype J]
    (e : I ≃ Fin H × Y) (f : J ≃ Fin H × Y)
    (U V : Matrix (Fin H) (Fin H) ℂ) {b c B : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : ∀ i j, ‖U i j‖ ≤ b) (hv : ∀ i j, ‖V i j‖ ≤ c)
    (P : Matrix J J ℂ) (h : ∀ i j, ‖P i j‖ ≤ B) (i j : I) :
    ‖(passiveTransport e f U * P * passiveTransport f e V) i j‖ ≤
      (Fintype.card J : ℝ) * ((Fintype.card J * (b * B)) * c) :=
  productEntry_norm_le (productEntry_norm_le (passiveEntryBound e f U hb hu) h)
    (passiveEntryBound f e V hc hv) i j

end Q484.Smooth
