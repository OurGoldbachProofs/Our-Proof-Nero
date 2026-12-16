import Q484.Compression.LocalShift

namespace Q484.Smooth
open Q484.Compression

theorem globalShiftCommute {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (C D : Matrix A A ℂ) (h : C * D = 1)
    (T : Matrix I I ℂ) :
    Matrix.blockDiagonal (fun _ : I => C) * registerShift A T *
      Matrix.blockDiagonal (fun _ : I => D) = registerShift A T :=
  local_conjugation (fun _ : I => C) (fun _ : I => D) T
    (fun _ _ _ => rfl) (fun _ => h)

end Q484.Smooth
