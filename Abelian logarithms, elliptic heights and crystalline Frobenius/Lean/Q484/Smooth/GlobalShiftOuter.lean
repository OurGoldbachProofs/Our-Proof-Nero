import Q484.Corners.JetShift_outer
import Q484.Smooth.GlobalShiftCommute
import Q484.Corners.CosetShift
import Q484.Tensor.Rank

namespace Q484.Smooth
open Q484.Corners Q484.Compression Q484.Tensor
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {α β G T Y X : Type} [Fintype α] [Fintype β] [Fintype G]
    [DecidableEq α] [DecidableEq β] [DecidableEq G]
    [Fintype T] [Fintype Y] [Fintype X] [DecidableEq T] [DecidableEq Y] [DecidableEq X]
    {d N k : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (e : Fin k ≃ α × β × Fin d) (J : ℕ)

theorem globalShift_outer_eq
    (U : Matrix X (T × Y × (α × β → JetIndex d J × G)) ℂ)
    (R : Matrix (T × Y × (α × β → JetIndex d J × G)) X ℂ)
    (C D : Matrix T T ℂ) (h : C * D = 1) (b : Fin k → ℤ) :
    let E := Equiv.prodCongr (Equiv.refl Y) (jetBoxEquiv q hq e J)
    let V := (U * Matrix.blockDiagonal (fun _ : Y × (α × β → JetIndex d J × G) => C)).submatrix id (Prod.map id E)
    let A := (Matrix.blockDiagonal (fun _ : Y × (α × β → JetIndex d J × G) => D) * R).submatrix (Prod.map id E) id
    U * registerShift T (registerShift Y (jetShift q e J b)) * R =
      V * registerShift T (registerShift Y (globalMatrix N (jetOrigin (J := J) N e) (-b) 1)) * A := by
  intro E V A
  let C₀ := Matrix.blockDiagonal (fun _ : Y × (α × β → JetIndex d J × G) => C)
  let D₀ := Matrix.blockDiagonal (fun _ : Y × (α × β → JetIndex d J × G) => D)
  let B := registerShift Y (jetShift q e J b)
  calc
    _ = (U * C₀) * registerShift T B * (D₀ * R) := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc U C₀,Matrix.mul_assoc U (C₀ * _)]
      rw [show C₀ * registerShift T B * D₀ = registerShift T B from globalShiftCommute C D h B]
    _ = _ := jetShift_outer_eq q hq e J (U * C₀) (D₀ * R) b

end Q484.Smooth
