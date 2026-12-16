import Q484.Smooth.Station
import Q484.Smooth.WaveBasis

namespace Q484.Smooth

open Finset

/-- One additive correction in the original cyclic basis, simultaneously
on every column, with no exceptional vectors left over. -/
theorem correctedStation (n j N : ℕ) [NeZero N] (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    let C : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun a =>
      (correctedHalf centeredLength (cosineDensity n) δ b
        ((2 : ℝ)^j * (a.val / (N : ℝ))) : ℂ))
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ) (R : Matrix (Fin N) (Fin N) ℂ),
      (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^j * n) ∧
      (R.rank : ℝ) ≤ 8 * δ * N + 4 * (2 : ℝ)^j ∧
      ((∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)) + R) * waveMatrix N =
        waveMatrix N * C := by
  intro C
  obtain ⟨w,u,hw,hr⟩ := smoothStation n j N b hδ
  let A := ∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)
  let B := waveMatrix N * C - A * waveMatrix N
  obtain ⟨V,hV⟩ := waveMatrix_isUnit N
  refine ⟨w,u,B * (↑V⁻¹ : Matrix (Fin N) (Fin N) ℂ),hw,?_,?_⟩
  · exact (Nat.cast_le.mpr (Matrix.rank_mul_le_left B _)).trans hr
  · rw [Matrix.add_mul, Matrix.mul_assoc, ← hV, V.inv_mul, Matrix.mul_one, hV]
    unfold B A
    abel

end Q484.Smooth

