import Q484.Smooth.GlobalShiftExact
import Q484.Smooth.GlobalBlocks
import Q484.Smooth.MultiJointLift
import Q484.Smooth.SimplexSample

namespace Q484.Smooth
open Q484.Compression Q484.Corners
open scoped Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

variable {A Λ R G : Type} [Fintype A] [DecidableEq A] [Fintype Λ] [DecidableEq Λ]
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] {d J : ℕ}

noncomputable def globalShiftJoint (A : Type) [DecidableEq A]
    (L : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) :=
  ((1 : Matrix A A ℂ) ⊗ₖ jointMatrix L).submatrix
    (multiJointRows A R G d J) (multiJointRows A R G d J)

theorem globalShiftProduct (Λ A : Type) [Fintype Λ] [DecidableEq Λ] [Fintype A] [DecidableEq A]
    (L U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) :
    globalBlocks (fun _ : Λ => globalShiftJoint A L) * globalBlocksC Λ (multiJointC A U) =
      globalBlocksC Λ (multiJointC A (fun r => L r * U r)) := by
  have hm : globalShiftJoint A L * multiJointC A U = multiJointC A (fun r => L r * U r) := by
    unfold globalShiftJoint multiJointC
    rw [← Spectral.gaugeSubmatrixMul (multiJointRows A R G d J) (multiJointRows A R G d J) id,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    unfold jointMatrix
    rw [piMatrix_mul]
  rw [← hm]
  unfold globalBlocksC globalBlocks
  rw [Matrix.blockDiagonal_mul (fun _ : Λ => globalShiftJoint A L) (fun _ => multiJointC A U),
    Spectral.gaugeSubmatrixMul Prod.swap (Equiv.prodComm Λ _) (globalBlocksIndex Λ A _)]
  rfl

theorem globalShiftProduct_inside {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N k : ℕ} [NeZero N]
    (Λ A : Type) [Fintype Λ] [DecidableEq Λ] [Fintype A] [DecidableEq A]
    (q : α × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (e : Fin k ≃ α × β × Fin d) (b : Fin k → ℤ)
    (L U : α × β → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (h : ∀ r (f g : JetIndex d J × G), (∀ j : Fin d,
      ((q r f.2 j).val : ℤ) + (N : ℤ) * (f.1.val j : ℤ) =
        ((q r g.2 j).val : ℤ) + (N : ℤ) * (g.1.val j : ℤ) + b (e.symm (r.1,r.2,j))) →
      ∀ i, (L r * U r) i f = U r i g)
    (i : Λ × ((A × (α × β → G)) × (α × β → JetIndex d J))) (a : A) (y : Λ)
    (w : α × β → JetIndex d J) (x : Fin k → Fin N) (hx : x ∉ crossingRows N (-b)) :
    (globalBlocks (fun _ : Λ => globalShiftJoint A L) * globalBlocksC Λ (multiJointC A U))
      i (a,y,jetBoxEquiv q hq e J (w,x)) =
    globalBlocksC Λ (multiJointC A U) i (a,y,jetBoxEquiv q hq e J (w,shiftLetters N (-b) x)) := by
  rw [globalShiftProduct]
  have hc (r : α × β) := h r (jetBoxEquiv q hq e J (w,x) r)
    (jetBoxEquiv q hq e J (w,shiftLetters N (-b) x) r)
    (fun j => congrFun (globalShiftInside q hq e b w x hx) (r.1,r.2,j))
  have kron {B C : Type} (P : Matrix B B ℂ) (V : Matrix C C ℂ) (u v : B × C) :
      (P ⊗ₖ V) u v = P u.1 v.1 * V u.2 v.2 := rfl
  simp only [globalBlocksC, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    globalBlocksIndex, Equiv.coe_fn_mk, multiJointC, kron, id_eq,
    jointMatrix, piMatrix_apply, hc]

end Q484.Smooth
