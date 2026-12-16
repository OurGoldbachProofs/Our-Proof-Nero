import Q484.Tensor.ProbeDiagonal
import Q484.Spectral.IncidentProduct

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
attribute [local instance] FixedPorts.positive
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {r R : ℕ} {A : Type} [Fintype A] {U : A → FixedPorts r R}
    {g : Fin r → ℝ} (d : PortChoice U g) (P : OrdinarySystem (Fin r))

theorem probeDiagonalValue :
    P.value (latticeSiteAlphabet U) (probeTensor d) =
      ∏ j, P.value (fun s => s ∈ (U j).sites → ZMod (U j).m)
        (fullDiagonal ((U j).sites : Set (Fin r)) (ZMod (U j).m)) := by
  rw [← P.mult A (fun j s => s ∈ (U j).sites → ZMod (U j).m)
    (fun j => fullDiagonal ((U j).sites : Set (Fin r)) (ZMod (U j).m))]
  rw [funext (probeDiagonal d)]
  exact P.relabel (D := latticeSiteAlphabet U)
    (E := fun s => ∀ j, s ∈ (U j).sites → ZMod (U j).m)
    (probeIncidence U) _

theorem probeDiagonalCost (a : ℝ) :
    a * (log (P.value (latticeSiteAlphabet U) (probeTensor d)) / log 2) =
      ∑ j, a * (log (P.value (fun s => s ∈ (U j).sites → ZMod (U j).m)
        (fullDiagonal ((U j).sites : Set (Fin r)) (ZMod (U j).m))) / log 2) := by
  rw [probeDiagonalValue d P, Real.log_prod, Finset.sum_div, Finset.mul_sum]
  intro j _
  exact (zero_lt_one.trans_le (ordinary_one_le (d := fun s : Fin r => s ∈ (U j).sites → ZMod (U j).m) _
    (fullDiagonal_ne_zero ((U j).sites : Set (Fin r)) (ZMod (U j).m))
    (P.value (fun s => s ∈ (U j).sites → ZMod (U j).m)) (P.value (fun _ => Unit))
    (P.mono _ _) P.unit)).ne'

end Q484.Tensor

