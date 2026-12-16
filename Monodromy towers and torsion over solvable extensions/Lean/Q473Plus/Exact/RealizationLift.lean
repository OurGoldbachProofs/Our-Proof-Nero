import Q473Plus.Exact.Realization
import Q473Plus.Exact.RealizationDepth

namespace Q473Plus.Exact.Words

variable {R K : Type*} [CommRing R] [CommRing K] {n : ℕ}

def weighted (p : R) (a s : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => p ^ entryDepth a n s i.val j.val * X i j

theorem weighted_trace (p : R) (a s : ℕ) (hs : 0 < s) (hlt : s ≤ n)
    (X : Matrix (Fin n) (Fin n) R) :
    (weighted p a s X).trace = p ^ (a + 1) * X.trace := by
  simp [Matrix.trace, weighted, diagonal_depth hs hlt, Finset.mul_sum]

theorem lift_trace (f : R →+* K) (sur : Function.Surjective f)
    (i : Fin n) (X : Matrix (Fin n) (Fin n) K) (hx : X.trace = 0) :
    ∃ A : Matrix (Fin n) (Fin n) R, A.trace = 0 ∧ A.map f = X := by
  choose g hg using sur
  let B := X.map g
  have hb : f B.trace = 0 := by
    rw [← hx]
    simp [Matrix.trace, B, map_sum, hg]
  refine ⟨B - Matrix.single i i B.trace, by simp, ?_⟩
  ext j k
  simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.single_apply]
  split <;> simp [hb, B, hg]

theorem weighted_readout (f : R →+* K) (p : R) (hp : f p = 0)
    (a s : ℕ) (hs : s ≤ n) (first last middle : Fin n)
    (hf : first.val = 0) (hl : last.val = n - 1)
    (X Y : Matrix (Fin n) (Fin n) R) :
    ∃ x y : Fin n → R,
      (∀ i, weighted p a s X i last + weighted p a s Y i middle =
        p ^ rowDepth a n s i.val * x i) ∧
      (∀ j, -weighted p a s X first j = p ^ colDepth a s j.val * y j) ∧
      (f ∘ x, f ∘ y) = readout first last middle
        (fun i => leading K a n s i.val middle.val) (X.map f) (Y.map f) := by
  choose z hz hm using fun i : Fin n =>
    scaled_leading f p hp a n s i.val middle.val i.isLt middle.isLt hs (Y i middle)
  refine ⟨fun i => X i last + z i, fun j => -X first j, ?_, ?_, ?_⟩
  · intro i
    simp only [weighted, Matrix.of_apply, hl, last_column i.isLt hs, hz i, mul_add]
  · intro j
    simp [weighted, hf, first_row j.isLt hs]
  · ext i <;> simp [readout, hm]

end Q473Plus.Exact.Words
