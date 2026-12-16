import Q484.Height.ScaleGrid
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Criterion Q484.Main MvPolynomial Filter
noncomputable section

variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

/-- The arithmetic and approximation inputs at one stopping index.
The exponent b controls only the original nodes and their weights. -/
structure MarkedResidual (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (p : MvPolynomial (MarkIndex I J) ℚ) (fp : K)
    (a : MarkIndex I J → ℤ) (r : ℕ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (b l : ℕ) where
  k : ℕ
  lower : l ≤ k
  upper : k ≤ 2*l
  N : ℕ
  m : Option (Fin N) → MarkIndex I J → ℂ
  anchor : m none = fun i => (a i : ℂ)
  d : Option (Fin N) → ℂ
  weight : ∀ i, ‖d i‖ ≤ (k:ℝ)^b
  node : ∀ i t, ‖m i t‖ ≤ (k:ℝ)^b
  W : Submodule ℂ (MarkPower I J r)
  stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix fst snd e n u c) x ∈ W
  rows : ℕ
  T : MarkPower I J r →ₗ[ℂ] (Fin rows → ℂ)
  E : (Fin rows → ℂ) →ₗ[ℂ] MarkPower I J r
  A : Matrix (Fin rows) (Fin rows) ℂ
  R : ℝ
  ε : ℝ
  kernel : ∀ x, T x = 0 → x ∈ W
  pivot : ∀ y, T (E y) = A.mulVec y
  embedded : ∀ y, ‖E y‖ ≤ ‖y‖
  det : 1 ≤ ‖A.det‖
  pos : 0 ≤ R
  adj : ∀ i j, ‖A.adjugate i j‖ ≤ R
  residual : ‖T (pureCoordinates (2*r) (markNormalized fst snd e n U v z 0 0))‖ ≤ ε
  small : (rows : ℝ) * (R * ε) ≤ ((2:ℝ)^(l^5))⁻¹
  trace : TraceData fp W Φ d (fun i => aeval (m i) p)
    (fun i => markedSample r U (m i)) none (((2:ℝ)^(k^4))⁻¹)

end
end Q484.Height
