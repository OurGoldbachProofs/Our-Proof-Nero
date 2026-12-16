import Q484.Smooth.GlobalShiftJointField
import Q484.Smooth.GlobalBlocks

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression Q484.Corners

variable {K : Type*} [Field K]

private theorem repeatMul {X Y B : Type*} [Fintype X] [Fintype Y]
    [Fintype B] [DecidableEq B] (e : Y ≃ X × B) (M N : Matrix X X K) :
    (Matrix.blockDiagonal (fun _ : B => M * N)).submatrix e e =
      (Matrix.blockDiagonal (fun _ : B => M)).submatrix e e *
      (Matrix.blockDiagonal (fun _ : B => N)).submatrix e e := by
  rw [← Spectral.gaugeSubmatrixMul e e e, ← Matrix.blockDiagonal_mul]

variable (Λ T : Type) [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]
    {R G : Type} [Fintype R] [DecidableEq R] [Fintype G] {d J : ℕ}
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K)

theorem letterTensorMul :
    globalBlocks (fun _ : Λ => globalShiftJointField T (fun a : R => Z a * U)) =
    globalBlocks (fun _ : Λ => globalShiftJointField T Z) *
    globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U)) := by
  let e : ((T × (R → G)) × (R → JetIndex d J)) ≃ ((R → JetIndex d J × G) × T) :=
    { toFun := fun i => (fun a => (i.2 a, i.1.2 a), i.1.1)
      invFun := fun i => ((i.2, fun a => (i.1 a).2), fun a => (i.1 a).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let P := fun W : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K =>
    Matrix.of fun i j : R → JetIndex d J × G => ∏ a, W a (i a) (j a)
  have he (W : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K) :
      globalShiftJointField T W =
        (Matrix.blockDiagonal (fun _ : T => P W)).submatrix e e := by
    ext i j : 1
    simp only [globalShiftJointField_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal_apply, e, Equiv.coe_fn_mk, P, Matrix.of_apply]
  have hp : P (fun a => Z a * U) = P Z * P (fun _ => U) := by
    ext i j : 1
    simp only [P, Matrix.of_apply, Matrix.mul_apply]
    rw [Fintype.prod_sum (fun a (x : JetIndex d J × G) => Z a (i a) x * U x (j a))]
    simp only [Finset.prod_mul_distrib]
  have h : globalShiftJointField T (fun a => Z a * U) =
      globalShiftJointField T Z * globalShiftJointField T (fun _ : R => U) := by
    rw [he, he Z, he (fun _ => U), hp, repeatMul e]
  simp only [h]
  exact repeatMul (Equiv.prodComm Λ _) (globalShiftJointField T Z)
    (globalShiftJointField T (fun _ : R => U))

theorem letterTensorMul_apply {I : Type*}
    (B : Matrix I (Λ × ((T × (R → G)) × (R → JetIndex d J))) K)
    (i : I) (j : Λ × ((T × (R → G)) × (R → JetIndex d J))) :
    (B * globalBlocks (fun _ : Λ => globalShiftJointField T (fun a : R => Z a * U))) i j =
      ∑ x, (B * globalBlocks (fun _ : Λ => globalShiftJointField T Z)) i x *
        (globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))) x j := by
  rw [letterTensorMul, ← Matrix.mul_assoc, Matrix.mul_apply]

end Q484.PositiveSection
