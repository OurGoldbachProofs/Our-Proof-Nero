import Q484.Spectral.LatticeCellProduct

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] LatticePorts.positive

variable {r R : ℕ} {g : Fin r → ℝ} {A : Type*} (D : A → LatticePorts r R g)

def readFree (legs : latticeLegs D) : latticeInputs D :=
  fun a k j y => legs a k ⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩ j

theorem readFree_copied (input : latticeInputs D) (word : latticeWords D) :
    readFree D (latticeCopiedLegs D input word) = input := by
  funext a k j y
  exact copiedLeg_free D input word a k j y

variable [Fintype A]

theorem latticeFreeProduct_eq (input : latticeInputs D) (legs : latticeLegs D) :
    latticeFreeProduct D input legs = portGate (readFree D legs = input) :=
  latticeInputProduct_eq D (readFree D legs) input

theorem latticeFreeSum (legs : latticeLegs D) (F : latticeInputs D → ℂ) :
    ∑ input, latticeFreeProduct D input legs * F input = F (readFree D legs) := by
  rw [Finset.sum_eq_single (readFree D legs)]
  · simp [latticeFreeProduct_eq, portGate]
  · intro input _ h
    simp [latticeFreeProduct_eq, portGate, Ne.symm h]
  · simp

end
end Q484.Spectral
