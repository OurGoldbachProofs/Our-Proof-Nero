import Q484.Tensor.PadMatrix
import Q484.Spectral.GaugeChain

namespace Q484.Tensor
open Q484.Compression Q484.Spectral

variable {X Y J K : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Carry the inclusion through the whole product. At length zero
the two identity matrices have different sizes. -/
theorem padGauge_right (e : X ↪ Y) (M : ℕ → Matrix X X ℂ) (R : Matrix X K ℂ) (s : ℕ) :
    gaugeProduct (fun i => padMatrix e (M i)) s * padRight e R =
      padRight e (gaugeProduct M s * R) := by
  induction s with
  | zero => simp [gaugeProduct]
  | succ s ih =>
    rw [gaugeProduct, Matrix.mul_assoc, ih, gaugeProduct]
    unfold padMatrix padRight
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (inclusion e).transpose, retract_inclusion, Matrix.one_mul]

theorem padGauge (e : X ↪ Y) (L : Matrix J X ℂ) (M : ℕ → Matrix X X ℂ)
    (R : Matrix X K ℂ) (s : ℕ) :
    padLeft e L * (gaugeProduct (fun i => padMatrix e (M i)) s * padRight e R) =
      L * (gaugeProduct M s * R) := by
  rw [padGauge_right]
  unfold padLeft padRight
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inclusion e).transpose,
    retract_inclusion, Matrix.one_mul]

theorem padGauge_assoc (e : X ↪ Y) (L : Matrix J X ℂ) (M : ℕ → Matrix X X ℂ)
    (R : Matrix X K ℂ) (s : ℕ) :
    padLeft e L * gaugeProduct (fun i => padMatrix e (M i)) s * padRight e R =
      L * gaugeProduct M s * R := by
  rw [Matrix.mul_assoc, padGauge, Matrix.mul_assoc]

end Q484.Tensor
