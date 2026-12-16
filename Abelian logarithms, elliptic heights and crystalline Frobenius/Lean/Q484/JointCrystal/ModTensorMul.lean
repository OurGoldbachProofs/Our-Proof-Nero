import Q484.JointCrystal.Reduction
import Q484.Tensor.Determinant

namespace Q484.JointCrystal
open Q484.Crystal
variable {ι κ : Type} [Fintype (Col ι κ)] {k : ℕ}

theorem modTensor_mul (p : ℕ) [Fact p.Prime]
    (A B : Matrix (Col ι κ) (Col ι κ) (ZMod p))
    (x : (Fin k → Col ι κ) → ZMod p) :
    modTensor p (A * B) x = modTensor p A (modTensor p B x) := by
  classical
  funext i
  exact Q484.Tensor.sampleAction_mul A B x i

end Q484.JointCrystal
