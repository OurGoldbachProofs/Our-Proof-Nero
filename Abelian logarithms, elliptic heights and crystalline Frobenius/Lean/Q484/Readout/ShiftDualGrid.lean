import Q484.Readout.ShiftTransport
import Q484.Readout.ShiftDual

namespace Q484.Readout
noncomputable section
open scoped Fin.CommRing
variable {n N d : ℕ} [NeZero N] {G E : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) (κ : (ZMod N)ˣ)

def dualGrid (x : Multiplicative (FullGrid (Fin n) N)) : Fin d → ZMod N :=
  dualShift (shiftTransport label hi ho Q hf g h) κ (shiftRow h x.toAdd)

theorem dualGrid_bijective : Function.Bijective (dualGrid label hi ho Q hf g h κ) :=
  (dualShift (shiftTransport label hi ho Q hf g h) κ).bijective.comp (shiftQ h N).bijective

theorem dualGrid_mul (x y : Multiplicative (FullGrid (Fin n) N)) :
    dualGrid label hi ho Q hf g h κ (x*y) =
      dualGrid label hi ho Q hf g h κ x + dualGrid label hi ho Q hf g h κ y := by
  unfold dualGrid
  change dualShift _ _ (shiftRow h (x.toAdd + y.toAdd)) = _
  rw [funext (shiftRow_add h x.toAdd y.toAdd)]
  exact map_add (dualShift (shiftTransport label hi ho Q hf g h) κ)
    (shiftRow h x.toAdd) (shiftRow h y.toAdd)

theorem dualGrid_pair (x : Multiplicative (FullGrid (Fin n) N)) (y : FullGrid (Fin n) N) :
    shiftResidue label hi ho Q hf g h (dualGrid label hi ho Q hf g h κ x) y =
      κ.val * ∑ j, shiftRow h x.toAdd j * shiftRow h y j := by
  have he := dualShift_pair (shiftTransport label hi ho Q hf g h) κ
    (shiftRow h x.toAdd) (shiftRow h y)
  rw [shiftTransport_apply] at he
  exact he

def shiftGridMatrix : Matrix (Fin d) (Fin d) (ZMod N) :=
  Matrix.of fun i j => shiftTransport label hi ho Q hf g h (Pi.single j 1) i

theorem dualGrid_matrix (x : Multiplicative (FullGrid (Fin n) N)) (j : Fin d) :
    ∑ i, dualGrid label hi ho Q hf g h κ x i * shiftGridMatrix label hi ho Q hf g h i j =
      κ.val * (shiftQ h N x).toAdd j := by
  have he := dualShift_pair (shiftTransport label hi ho Q hf g h) κ
    (shiftRow h x.toAdd) (Pi.single j 1)
  simpa [dualGrid, shiftGridMatrix, shiftQ_apply, Pi.single_apply] using he

end
end Q484.Readout
