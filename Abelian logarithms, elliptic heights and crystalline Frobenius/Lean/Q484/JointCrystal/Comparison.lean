import Q484.JointCrystal.Grid
import Q484.JointCrystal.ManyTests
import Q484.Crystal.FrameCriterion
import Q484.Crystal.IntegerOrbit
import Q484.Criterion.TraceTransport

namespace Q484.JointCrystal
open Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial
noncomputable section

abbrev Node (ι κ : Type) (N : ℕ) := MarkIndex ι κ ⊕ Fin 5 → Fin N
variable {ι κ K H : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K] [NormedAddCommGroup H] [NormedSpace ℂ H]
  {N k : ℕ}

def shearAt (i : Node ι κ N) (u : Fin 5) : ℂ := (i (.inr u)).val
def markAt (i : Node ι κ N) (u : MarkIndex ι κ) : ℂ := (i (.inl u)).val
def gridVector (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) (i : Node ι κ N) :
    FrameTensor ι κ k :=
  tensorPower k (rawFrame U (fiveShears (shearAt i)) (markAt i))
def gridValue (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (i : Node ι κ N) : ℂ := aeval (gridEntries _ N i) p

/-- Stopped subspace, projection to the nonpure coordinates and the
two marking operations. The finite test set precedes the mesh size. -/
structure Orbit (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset (Fin 5 → ℤ)) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (W : Submodule ℂ (FrameTensor ι κ k)) (D : Node ι κ N → ℝ) where
  V : Matrix (Fin 2) (Fin 2) ℂ
  P : FrameTensor ι κ k →L[ℂ] H
  R : H →L[ℂ] FrameTensor ι κ k
  L : FrameTensor ι κ k →L[ℂ] FrameTensor ι κ k
  G : Node ι κ N → FrameTensor ι κ k →L[ℂ] FrameTensor ι κ k
  x : FrameTensor ι κ k
  v : FrameTensor ι κ k
  modular : ManyTests W P s
  hR : ∀ y ∈ W, R (P y) ∈ W ∧ P (R (P y)) = P y
  hL : ∀ y ∈ W, L y ∈ W
  hG : ∀ i, ∀ y ∈ W, G i y ∈ W
  he : U.det = V.det
  hv : V.det ≠ 0
  rem : L x = tensorPower k (unmarkedColumns V U)
  hx : P (L x) = 0
  restore : ∀ i, G i (tensorPower k (rawFrame U (fiveShears (shearAt i)) 0)) =
    gridVector k U i
  hw : v ∈ W
  err : ∀ i, ‖G i‖ * (‖tensorCLM k (pureColMatrix (ι := ι) (κ := κ)
    (U * fiveShears (shearAt i) * V⁻¹))‖ * ((1 + ‖R‖ * ‖P‖) * (‖L‖ * ‖x-v‖))) ≤ D i

theorem finiteOrbit (ι κ H : Type) [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (k : ℕ) :
    ∃ s : Finset (Fin 5 → ℤ), ∀ {N : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
      (W : Submodule ℂ (FrameTensor ι κ k)) (D : Node ι κ N → ℝ),
      Orbit H s U W D → ∀ i, ∃ y ∈ W, ‖gridVector k U i - y‖ ≤ D i := by
  obtain ⟨s,hs⟩ := frame_orbit_bound (H := H) ι κ k
  refine ⟨s, ?_⟩
  intro N U W D o i
  obtain ⟨y,hy,he⟩ := hs W o.P o.R o.L (o.G i) o.x o.v o.V U
    (fiveShears (shearAt i)) (markAt i) o.modular.tests o.hR o.hL (o.hG i) o.he o.hv
    (fiveShears_det _) o.rem o.hx (o.restore i) o.hw
  exact ⟨y,hy,he.trans (o.err i)⟩

end
end Q484.JointCrystal
