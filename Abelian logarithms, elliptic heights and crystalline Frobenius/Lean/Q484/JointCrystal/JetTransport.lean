import Q484.JointCrystal.JetDet
import Q484.JointCrystal.JetUnit

namespace Q484.JointCrystal
open Matrix Q484.Crystal Q484.Criterion
noncomputable section
variable {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

theorem jet_sample_SL (k : ℕ) (U B A : Matrix (Fin 2) (Fin 2) ℂ)
    (m n : MarkIndex ι κ → ℂ) (c d : Cross ι κ ℂ) (f g : ℂ) (hB : B.det = 1) :
    tensorCLM k (periodMatrix U * jetMatrix B m c)
      (polyH k (tensorPower k) (jetMatrix B m c) (jetMatrix A n d)
        (jetDirection ι κ ℂ) f g) =
      tensorPower k (rawFrame U B m) - (f / g) • tensorPower k (rawFrame U A n) := by
  rw [jet_sample_transport, jetMatrix_det B m c hB, one_pow, one_smul]

theorem jet_polyH_true (k : ℕ) (B A : Matrix (Fin 2) (Fin 2) ℂ)
    (m n : MarkIndex ι κ → ℂ) (c d : Cross ι κ ℂ) (f g : ℂ) (hB : B.det = 1)
    (hf : f = 0) :
    polyH k (tensorPower k) (jetMatrix B m c) (jetMatrix A n d)
      (jetDirection ι κ ℂ) f g = tensorPower k (jetDirection ι κ ℂ) :=
  polyH_true k _ _ _ _ f g (jetMatrix_det B m c hB) hf

end
end Q484.JointCrystal
