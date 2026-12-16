import Q484.Tensor.ProbeTriple
import Q484.Tensor.ProbeDiagonalCost

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
attribute [local instance] FixedPorts.positive
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem tripleProbeCost {X : Type} {r R : ℕ} (s : Finset X) (n : ℕ) (idx : ↥s ↪ Fin r)
    {g : Fin r → ℝ} (d : PortChoice (triplePorts R s n idx) g) (P : OrdinarySystem (Fin r))
    (a : ℝ) (m : X → X → ℝ) (hm : ∀ x ∈ s, m x x = 0)
    (wire : ∀ (x y : ↥s), x ≠ y →
      a * (log (P.value (fun i => i ∈ ({idx x,idx y} : Finset (Fin r)) → ZMod 2)
         (fullDiagonal (({idx x,idx y} : Finset (Fin r)) : Set (Fin r)) (ZMod 2))) / log 2) = m x.val y.val) :
    a * (log (P.value (latticeSiteAlphabet (triplePorts R s n idx)) (probeTensor d)) / log 2) =
       3 * probeWeight s n m := by
  have he := probeDiagonalCost d P a
  refine Eq.trans ?_ (he.trans ?_)
  · congr 5 <;> exact Subsingleton.elim _ _
  rw [← triple_wire_sum s n m hm]
  exact Finset.sum_congr rfl fun j _ => wire _ _ j.2.2.property

end Q484.Tensor


