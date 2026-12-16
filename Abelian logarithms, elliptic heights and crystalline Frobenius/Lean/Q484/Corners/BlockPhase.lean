import Q484.Corners.BlockShift
import Q484.Smooth.LabelAction
import Q484.Smooth.SpectatorAction
import Q484.Compression.SpectatorBlocks

namespace Q484.Corners
open Q484.Compression Q484.Smooth MvPolynomial

variable {σ Λ W R L : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype Λ] [DecidableEq Λ] [DecidableEq W] [Fintype R] [DecidableEq R]
    {N : ℕ} [NeZero N]

theorem phaseActionWeighted (full : Finset σ) (m J : ℕ) (u : ℂ × (σ → ℂ)) :
    phaseAction full m J u = retainedMatrix full m J (polyMul
      (phaseCoupling (J + full.card * (m-1)) (fun k => Complex.exp u.1 * expWeight k)
        (phaseLinear u.2))) := by
  have h (n : ℕ) (P : MvPolynomial σ ℂ) :
      phaseCoupling n (fun k => Complex.exp u.1 * expWeight k) P =
        C (Complex.exp u.1) * phaseCoupling n expWeight P := by
    simp only [phaseCoupling, Finset.mul_sum, map_mul, mul_assoc]
  rw [h]
  let P := phaseCoupling (J + full.card * (m-1)) expWeight (phaseLinear u.2)
  ext i j : 1
  change Complex.exp u.1 * (P * monomial j.val.val 1).coeff i.val.val =
    (C (Complex.exp u.1) * P * monomial j.val.val 1).coeff i.val.val
  rw [mul_assoc, coeff_C_mul]

theorem blockPhase (full : Finset σ) (m J : ℕ)
    (v : L → (R → Fin N) → W → (↥full → Λ) → ℂ × (σ → ℂ)) (s : L) :
    let e := boxEquiv (RetainedBox full m J) (↥full → Λ) W (R → Fin N)
    (blockAlphabet N (fun l i => spectatorAction W (labelAction full m J)
      (fun w => v l i w)) (Sum.inr s)).submatrix e e =
      Matrix.blockDiagonal (fun p : (↥full → Λ) × W × (R → Fin N) =>
        phaseAction full m J (v s p.2.2 p.2.1 p.1)) := by
  intro e
  let A := fun i w l => phaseAction full m J (v s i w l)
  have h := spectator_blocks (fun i w => Matrix.blockDiagonal (A i w))
  have h' := spectator_blocks (fun p : W × (R → Fin N) => A p.2 p.1)
  rw [← h', ← h]
  rfl

theorem blockPhaseWeighted (full : Finset σ) (m J : ℕ)
    (v : L → (R → Fin N) → W → (↥full → Λ) → ℂ × (σ → ℂ)) (s : L) :
    let e := boxEquiv (RetainedBox full m J) (↥full → Λ) W (R → Fin N)
    let z := fun p : (↥full → Λ) × W × (R → Fin N) => v s p.2.2 p.2.1 p.1
    (blockAlphabet N (fun l i => spectatorAction W (labelAction full m J)
      (fun w => v l i w)) (Sum.inr s)).submatrix e e =
      Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling (J + full.card * (m-1)) (fun k => Complex.exp (z p).1 * expWeight k)
          (phaseLinear (z p).2)))) := by
  intro e z
  refine (blockPhase full m J v s).trans ?_
  apply congrArg Matrix.blockDiagonal
  funext p
  exact phaseActionWeighted full m J (z p)

end Q484.Corners
