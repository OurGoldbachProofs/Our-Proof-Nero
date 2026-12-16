import Q484.Compression.DistinguishedLift
import Q484.Compression.GridDiagonal
import Q484.Smooth.TensorShift
import Q484.Smooth.TensorWave

noncomputable section
namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker
variable {H m N s : ℕ} [NeZero N] {Y F I : Type*}
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)

def fullGridLeft : Matrix I (testGrid H m N) ℂ :=
  ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ
    (A.submatrix id f * tensorWave (Fin m) N)).submatrix e id

def fullGridRight : Matrix (testGrid H m N) I ℂ :=
  ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ
    ((tensorWave (Fin m) N)⁻¹ * D.submatrix f id)).submatrix id e

def fullTranslation (N : ℕ) [NeZero N] (x : ℝ) (t : Fin (m*s) × Bool)
    (w : ℕ → ℂ) (u : ℕ → ℤ) :=
  ∑ k ∈ Finset.range (2*⌊x^3/2⌋₊+1),
    w k • tensorCyclicShift N (Pi.single (gridActive t) (u k))

def fullWaveStation (x : ℝ) (t : Fin (m*s) × Bool) (w : ℕ → ℂ) (u : ℕ → ℤ) :=
  A.submatrix id f * fullTranslation N x t w u * D.submatrix f id

end Q484.Compression
