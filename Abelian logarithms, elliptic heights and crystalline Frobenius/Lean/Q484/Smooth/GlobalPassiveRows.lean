import Q484.Smooth.GlobalPassiveAction
import Q484.Smooth.GlobalCouplingChart

namespace Q484.Smooth
open Q484.Compression Q484.Upper
open scoped Kronecker
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000

variable {Q Λ X F W P Y : Type} {H : ℕ}
theorem globalPassiveAction_rows {Z : Type} {σ T : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq T] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype Λ] [DecidableEq Λ] [Fintype F] [DecidableEq F]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [DecidableEq P] {k n : ℕ} [NeZero n]
    (full : Finset σ) (m J : ℕ)
    (lab : Λ ≃ (↥full → T) × Q) (fr : W × (Fin k → Fin n) ≃ F)
    (orb : RetainedBox full m J × (↥full → T) ≃ P × Y)
    (row : (Q × X) × P ≃ Fin H) (idx : (Fin k → Fin n) × ((Q × W) × P) ≃ Fin H)
    (rows : Z ≃ RetainedBox full m J × X) (M : Matrix X F ℂ) (D : Matrix F X ℂ)
    (S : Finset (Finset (Fin k))) (q : ↥S → Q × W → (↥full → T) → ℂ × (σ → ℂ))
    (s : Finset (Fin k))
    (B : Λ × F → Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ)
    (hb : ∀ i, B i = phaseAction full m J (couplingPhase S q s (globalPassiveLabels lab fr i))) :
    let E := globalPassiveRow lab orb row
    let R := passiveEquiv (spectatorEquiv orb (Q × W)) idx
    globalBlocksC Λ (((1 : Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ) ⊗ₖ M).submatrix rows id) *
      Matrix.blockDiagonal B *
      globalBlocksD Λ (((1 : Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ) ⊗ₖ D).submatrix id rows) =
    passiveTransport (((Equiv.refl Λ).prodCongr rows).trans E) R (globalPassiveCore fr row idx M) *
      selectionAlphabet n S q (spectatorAction (Q × W) (labelAction full m J)) (Sum.inr s) *
      passiveTransport R (((Equiv.refl Λ).prodCongr rows).trans E) (globalPassiveCore fr row idx D.transpose).transpose := by
  intro E R

  have h := congrArg (fun A : Matrix _ _ ℂ =>
    A.submatrix ((Equiv.refl Λ).prodCongr rows) ((Equiv.refl Λ).prodCongr rows))
      (globalPassiveAction full m J lab fr orb row idx M D S q s B hb)

  rw [Spectral.gaugeSubmatrixMul _ (Equiv.refl _) _,
    Spectral.gaugeSubmatrixMul _ (Equiv.refl _) _,
    Spectral.gaugeSubmatrixMul _ (Equiv.refl _) _,
    Spectral.gaugeSubmatrixMul _ (Equiv.refl _) _] at h
  exact h

end
end Q484.Smooth

