import Q484.Tensor.WordApprox
import Q484.Smooth.EntryRound

namespace Q484.Upper
open Q484.Tensor Q484.Smooth
open scoped NumberField

variable {K J L W U : Type} [Field K] [NumberField K]
  {X : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

set_option maxHeartbeats 900000 in
/-- The factor estimate for selectedChain, with the arithmetic array
embedded after multiplication. Repeated occurrences of a letter use the
same approximation, including at the terminal position. -/
theorem wordFactors (σ : K →+* ℂ)
    (s : L → J → Finset W) (w : L → J → W → K)
    (c : L → ∀ j, Matrix (X j) (X j) K)
    (letters : L → J → W → List U) (last : L → J → W → U)
    (A : ∀ j, U → Matrix (X j) (X j) K) (D : ∀ j, U → Matrix (X j) (X j) ℂ)
    (B ε b δ : J → ℝ)
    (ha : ∀ j u x y, entryApprox (B j) (ε j) (σ (A j u x y)) (D j u x y))
    (hr : ∀ l j x y, ‖σ (c l j x y)‖ + (∑ k ∈ s l j, ‖σ (w l j k)‖ *
      ((Fintype.card (X j) : ℝ) ^ (letters l j k).length *
        B j ^ ((letters l j k).length + 1))) ≤ b j)
    (herr : ∀ l j, (∑ k ∈ s l j, ‖σ (w l j k)‖ *
      ((Fintype.card (X j) : ℝ) ^ (letters l j k).length *
        ((letters l j k).length + 1 : ℕ) * B j ^ (letters l j k).length * ε j)) ≤
        δ j * b j) :
    ∀ l j x y, entryApprox (b j) (δ j * b j)
      ((weightedWords (s l j) (w l j) (c l j) (letters l j) (A j)
        (fun k => A j (last l j k))).map σ x y)
      (weightedWords (s l j) (fun k => σ (w l j k)) ((c l j).map σ) (letters l j)
        (D j) (fun k => D j (last l j k)) x y) := by
  intro l j x y
  rw [weightedWords_map]
  exact weightedWords_entryApprox (s l j) (fun k => σ (w l j k)) ((c l j).map σ)
    (letters l j) (fun u => (A j u).map σ) (D j)
    (fun k => (A j (last l j k)).map σ) (fun k => D j (last l j k))
    (B := B j) (δ := ε j) (ha j) (fun k _ => ha j (last l j k))
    (hr l j) (herr l j) x y

set_option maxHeartbeats 1200000 in
/-- One simultaneous choice of Gaussian dyadic matrices for all factors.
Denominators and bounds at every embedding accompany the selected errors. -/
theorem roundedWordFactors (σ : K →+* ℂ) (i : K) (hi : σ i = Complex.I)
    (bits : ℕ) (s : L → J → Finset W) (w : L → J → W → K)
    (c : L → ∀ j, Matrix (X j) (X j) K)
    (letters : L → J → W → List U) (last : L → J → W → U)
    (D : ∀ j, U → Matrix (X j) (X j) ℂ)
    (a B ε b δ : J → ℝ)
    (ha : ∀ j u x y, ‖D j u x y‖ ≤ a j)
    (hε : ∀ j, 2 / (2 : ℝ)^bits ≤ ε j) (hB : ∀ j, a j + ε j ≤ B j)
    (hr : ∀ l j x y, ‖σ (c l j x y)‖ + (∑ k ∈ s l j, ‖σ (w l j k)‖ *
      ((Fintype.card (X j) : ℝ) ^ (letters l j k).length *
        B j ^ ((letters l j k).length + 1))) ≤ b j)
    (herr : ∀ l j, (∑ k ∈ s l j, ‖σ (w l j k)‖ *
      ((Fintype.card (X j) : ℝ) ^ (letters l j k).length *
        ((letters l j k).length + 1 : ℕ) * B j ^ (letters l j k).length * ε j)) ≤
        δ j * b j) :
    ∃ A : ∀ j, U → Matrix (X j) (X j) K,
      (∀ j u x y, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (A j u x y)) ∧
      (∀ j u x y (τ : K →+* ℂ), ‖τ (A j u x y)‖ ≤ a j + 2 / (2 : ℝ)^bits) ∧
      ∀ l j x y, entryApprox (b j) (δ j * b j)
        ((weightedWords (s l j) (w l j) (c l j) (letters l j) (A j)
          (fun k => A j (last l j k))).map σ x y)
        (weightedWords (s l j) (fun k => σ (w l j k)) ((c l j).map σ) (letters l j)
          (D j) (fun k => D j (last l j k)) x y) := by
  classical
  choose A hA using fun (j : J) (u : U) =>
    gaussianDyadicEntryRound σ i hi bits (D j u) (ha j u) (hε j) (hB j)
  exact ⟨A, fun j u x y => (hA j u x y).1, fun j u x y => (hA j u x y).2.2,
    wordFactors σ s w c letters last A D B ε b δ (fun j u x y => (hA j u x y).2.1)
      hr herr⟩

end Q484.Upper
