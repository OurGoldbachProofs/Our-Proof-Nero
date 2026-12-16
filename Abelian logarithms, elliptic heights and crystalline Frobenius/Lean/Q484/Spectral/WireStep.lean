import Q484.Spectral.Stack

namespace Q484.Spectral
open scoped Classical

variable {C H : Type*} [Fintype C] [Fintype H]

/-- The end of a wire exposes its index unchanged. -/
noncomputable def wireEnd {I : Type*} (i j : I) : ℂ := if i = j then 1 else 0

/-- Main step. The horizontal C wire bypasses both stations, the
H wire goes from departure to arrival, where the bit is emitted. -/
theorem mainWire (L : Bool → Matrix H H ℂ) (b : Bool) (c c' : C) (h h' : H) :
    (∑ a : C, ∑ k : H, wireEnd c a * wireEnd c' a * wireEnd h k * L b h' k) =
      wireEnd c' c * L b h' h := by
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single h]
    · simp [wireEnd]
    · intro k _ hk
      simp [wireEnd, Ne.symm hk]
    · simp
  · intro a _ ha
    simp [wireEnd, Ne.symm ha]
  · simp

/-- Correction. The first and last wires run vertically from the two
horizontal projections, while the joint rank index follows the step.
Both bit slices use the same departure matrix. -/
theorem correctionWire (A B : Matrix (C × H) (C × H) ℂ) :
    ∃ (r : ℕ) (_ : r ≤ A.rank + B.rank)
      (arrival : Bool → Matrix (C × H) (Fin r) ℂ)
      (departure : Matrix (Fin r) (C × H) ℂ),
      ∀ (b : Bool) (c c' : C) (h h' : H),
        (∑ a : C, ∑ a' : C, ∑ k : Fin r,
          wireEnd c a * wireEnd c' a' * arrival b (a', h') k * departure k (a, h)) =
          (if b then A else B) (c', h') (c, h) := by
  obtain ⟨U, W, R, hA, hB⟩ := stackBits_factor A B
  refine ⟨_, stackBits_rank A B, fun b => if b then U else W, R, ?_⟩
  intro b c c' h h'
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single c']
    · cases b
      · simpa [wireEnd, Matrix.mul_apply] using
          congrArg (fun M : Matrix (C × H) (C × H) ℂ => M (c', h') (c, h)) hB
      · simpa [wireEnd, Matrix.mul_apply] using
          congrArg (fun M : Matrix (C × H) (C × H) ℂ => M (c', h') (c, h)) hA
    · intro a _ ha
      simp [wireEnd, Ne.symm ha]
    · simp
  · intro a _ ha
    simp [wireEnd, Ne.symm ha]
  · simp

end Q484.Spectral
