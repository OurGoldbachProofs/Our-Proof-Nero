import Q484.Smooth.GlobalPassive
import Q484.Smooth.GlobalCouplingChart

namespace Q484.Smooth
open Q484.Compression Q484.Upper
open scoped Kronecker
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000

variable {A L Q Λ X F W I P Y : Type} {H : ℕ}
  (labels : Λ ≃ L × Q) (reg : W × I ≃ F)

def globalPassiveLabels : Λ × F ≃ L × (Q × W) × I where
  toFun x := ((labels x.1).1, ((labels x.1).2,(reg.symm x.2).1), (reg.symm x.2).2)
  invFun y := (labels.symm (y.1,y.2.1.1),reg (y.2.1.2,y.2.2))
  left_inv x := by simp
  right_inv y := by simp

theorem globalPassiveLabels_cancel (A : Type) :
    ((Equiv.refl A).prodCongr (globalPassiveLabels labels reg)).trans
      (rightIndex A L (Q × W) I) = (globalPassiveCol labels reg A).symm := by
  ext x : 1
  rfl

theorem globalPassiveAction {σ T : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq T] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype Λ] [DecidableEq Λ] [Fintype F] [DecidableEq F]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [DecidableEq P] {k n : ℕ} [NeZero n]
    (full : Finset σ) (m J : ℕ)
    (lab : Λ ≃ (↥full → T) × Q) (fr : W × (Fin k → Fin n) ≃ F)
    (orb : RetainedBox full m J × (↥full → T) ≃ P × Y)
    (row : (Q × X) × P ≃ Fin H) (idx : (Fin k → Fin n) × ((Q × W) × P) ≃ Fin H)
    (M : Matrix X F ℂ) (D : Matrix F X ℂ)
    (S : Finset (Finset (Fin k))) (q : ↥S → Q × W → (↥full → T) → ℂ × (σ → ℂ))
    (s : Finset (Fin k))
    (B : Λ × F → Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ)
    (hb : ∀ i, B i = phaseAction full m J (couplingPhase S q s (globalPassiveLabels lab fr i))) :
    let E := globalPassiveRow lab orb row
    let R := passiveEquiv (spectatorEquiv orb (Q × W)) idx
    globalBlocksC Λ ((1 : Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ) ⊗ₖ M) *
      Matrix.blockDiagonal B *
      globalBlocksD Λ ((1 : Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ) ⊗ₖ D) =
    passiveTransport E R (globalPassiveCore fr row idx M) *
      selectionAlphabet n S q (spectatorAction (Q × W) (labelAction full m J)) (Sum.inr s) *
      passiveTransport R E (globalPassiveCore fr row idx D.transpose).transpose := by
  intro E R
  apply globalPassiveConjugation full m J S q s E R _ _ (globalPassiveLabels lab fr) _ _ B hb
  · dsimp only [E,R]
    rw [globalPassiveLabels_cancel, ← globalPassiveTransport lab orb fr row idx M]
    ext i j : 1
    simp
  · dsimp only [E,R]
    rw [globalPassiveLabels_cancel, ← globalPassiveTransportD lab orb fr row idx D]
    ext i j : 1
    simp

theorem globalPassiveAction_rank {K : Type} [Field K] (τ : K →+* ℂ) {σ T : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq T] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype Λ] [DecidableEq Λ] [Fintype F] [DecidableEq F]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [DecidableEq P] {k n : ℕ} [NeZero n]
    (full : Finset σ) (m J : ℕ)
    (lab : Λ ≃ (↥full → T) × Q) (fr : W × (Fin k → Fin n) ≃ F)
    (orb : RetainedBox full m J × (↥full → T) ≃ P × Y)
    (row : (Q × X) × P ≃ Fin H) (idx : (Fin k → Fin n) × ((Q × W) × P) ≃ Fin H)
    (M : Matrix X F ℂ) (D : Matrix F X ℂ)
    (S : Finset (Finset (Fin k))) (q : ↥S → Q × W → (↥full → T) → ℂ × (σ → ℂ))
    (s : Finset (Fin k))
    (B : Λ × F → Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ)
    (hb : ∀ i, B i = phaseAction full m J (couplingPhase S q s (globalPassiveLabels lab fr i))) 
    (Z : Λ → Matrix (RetainedBox full m J × X) (RetainedBox full m J × X) K) {r : ℕ}
    (hr : ∀ l, ((Z l).map τ -
      ((1 : Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ) ⊗ₖ M) *
      Matrix.blockDiagonal (fun i => B (l,i)) *
      ((1 : Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ) ⊗ₖ D)).rank ≤ r) :
    let E := globalPassiveRow lab orb row
    let R := passiveEquiv (spectatorEquiv orb (Q × W)) idx
    ((globalBlocks Z).map τ -
    passiveTransport E R (globalPassiveCore fr row idx M) *
      selectionAlphabet n S q (spectatorAction (Q × W) (labelAction full m J)) (Sum.inr s) *
      passiveTransport R E (globalPassiveCore fr row idx D.transpose).transpose).rank ≤ Fintype.card Λ * r := by
  intro E R
  dsimp only [E,R]
  rw [← globalPassiveAction full m J lab fr orb row idx M D S q s B hb]
  exact globalBlocks_rank τ Z B _ _ hr

end
end Q484.Smooth
