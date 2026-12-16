import Q484.Compression.DistinguishedRank
import Q484.Compression.ConditionedStation

noncomputable section
namespace Q484.Compression
open Q484.Smooth

variable {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type*} {I : Type*}
    [Fintype I] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ F j)
    (A : ∀ j, Matrix (Y j) (F j) ℂ) (D : ∀ j, Matrix (F j) (Y j) ℂ)

def waveLeft (j : Fin m) := (A j).submatrix id (f j) * waveMatrix N
def waveRight (j : Fin m) := (waveMatrix N)⁻¹ * (D j).submatrix (f j) id

def waveStation (x : ℝ) (t : Fin (m*s) × Bool) (w : ℕ → ℂ) (u : ℕ → ℤ)
    (j : Fin m) : Matrix (Y j) (Y j) ℂ :=
  if j = gridActive t then (A j).submatrix id (f j) *
    (∑ k ∈ Finset.range (2*⌊x^3/2⌋₊+1), w k • cyclicShift N (u k)) *
      (D j).submatrix (f j) id
  else waveLeft f A j * waveRight f D j


end Q484.Compression
