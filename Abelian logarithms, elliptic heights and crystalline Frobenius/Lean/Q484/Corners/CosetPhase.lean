import Q484.Corners.Reorder
import Q484.Corners.BlockPhase
import Q484.Compression.AssembleCoset

namespace Q484.Corners
open Q484.Smooth Q484.Compression Q484.Readout Q484.Tensor
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem pullCosetBlocks {A B Y : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (M : B → Matrix Y Y ℂ) :
    (Matrix.blockDiagonal M).submatrix (Prod.map id e) (Prod.map id e) =
      Matrix.blockDiagonal (fun i => M (e i)) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [Matrix.blockDiagonal, Matrix.submatrix]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : CosetInputs Ξ X D κ W k m J d₀ N full q)

theorem cosetPhase (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) (s : Finset (Fin k)) (hl : u.letter l = .inr s) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
    let v := fun w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun j => (u.e (t j)).1)) t
    let z := fun p : Λ₀ × W₀ × (Fin k → Fin N) =>
      let y := b (p.1,p.2.1)
      (∑ a, (u.x l s p.2.2 y.2 a : ℂ) • v y.2 a) y.1
    u.U₀ l = u.C.submatrix id e *
      Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling (J + full.card * (m-1)) (fun j => Complex.exp (z p).1 * expWeight j)
          (phaseLinear (z p).2)))) * u.R.submatrix e id := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z
  let V := fun t i w => ∑ a, (u.x l t i w a : ℂ) • v w a
  let g : Λ₀ × W₀ × (Fin k → Fin N) ≃ (↥full → u.Λ) × W × (Fin k → Fin N) :=
    (Equiv.prodAssoc Λ₀ W₀ (Fin k → Fin N)).symm.trans
      ((Equiv.prodCongr b (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  have h := congrArg (fun M => Matrix.submatrix M (Prod.map id g) (Prod.map id g))
    (blockPhaseWeighted full m J V s)
  dsimp only at h
  rw [pullCosetBlocks] at h
  have hu := u.U₀_eq l
  dsimp only at hu
  rw [hl, ← reorder_mul e] at hu
  exact hu.trans (congrArg (fun M => u.C.submatrix id e * M * u.R.submatrix e id) h)

end Q484.Corners
