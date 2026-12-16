import Q484.Spectral.LatticeSupport

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] LatticePorts.positive

def portGate (p : Prop) : ℂ := if p then 1 else 0

theorem prod_portGate {ι : Type*} [Fintype ι] (p : ι → Prop) :
    (∏ i, portGate (p i)) = portGate (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · simp [portGate, h]
  · rw [show portGate (∀ i, p i) = 0 by simp [portGate, h]]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [portGate, hi])

variable {r R : ℕ} {g : Fin r → ℝ} {A : Type*} [Fintype A]
  (D : A → LatticePorts r R g)

def latticeInputProduct (internal input : latticeInputs D) : ℂ :=
  ∏ a, ∏ k, ∏ j, ∏ y, portGate (internal a k j y = input a k j y)

def latticeOutputProduct (word : latticeWords D) (output : latticeOutputs D) : ℂ :=
  ∏ a, ∏ k, ∏ y : ↥(freeChecks R (D a).sites (D a).star), portGate
    (word a k ⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩ = output a k y)

def latticeCheckProduct (internal : latticeInputs D) (word : latticeWords D) : ℂ :=
  ∏ a, ∏ k, ∏ y, portGate
    ((D a).outCheck k y ((D a).outCell k y (word a k y)) +
      (∑ j : ↥((D a).sites.erase (D a).star),
        (D a).inCheck k y j ((D a).inCell k y j
          ((latticeSource (D a).m g (D a).mem (D a).largest (internal a k) y j).elim
            id (fun z => word a k z.val)))) = 0)

theorem latticeInputProduct_eq (internal input : latticeInputs D) :
    latticeInputProduct D internal input = portGate (internal = input) := by
  simp only [latticeInputProduct, prod_portGate, funext_iff]

theorem latticeOutputProduct_eq (input : latticeInputs D) (word : latticeWords D)
    (output : latticeOutputs D) :
    latticeOutputProduct D word output = portGate (latticeOutput D input word = output) := by
  simp only [latticeOutputProduct, prod_portGate, funext_iff, latticeOutput]

theorem latticeCheckProduct_eq (internal : latticeInputs D) (word : latticeWords D) :
    latticeCheckProduct D internal word = portGate (latticeValid D internal word) := by
  simp only [latticeCheckProduct, prod_portGate, latticeValid]

variable {L : Type*} [Fintype L] (sign : latticeInputs D → latticeWords D → L → Bool)

/-- Appendix B. After the cell copies have identified their incident
symbols, sum over all free input symbols and distinguished check symbols. -/
def latticeContraction (input : latticeInputs D) (output : latticeOutputs D) : ℂ :=
  ∑ internal : latticeInputs D, ∑ word : latticeWords D,
    latticeInputProduct D internal input * latticeCheckProduct D internal word *
      latticeOutputProduct D word output *
      (∏ l, if sign internal word l then (-1 : ℂ) else 1)

theorem latticeContraction_eq (input : latticeInputs D) (output : latticeOutputs D) :
    latticeContraction D sign input output =
      sweepCoefficient (latticeValid D) (latticeOutput D) sign input output := by
  unfold latticeContraction
  rw [Finset.sum_eq_single input]
  · unfold sweepCoefficient
    refine Finset.sum_congr rfl fun word _ => ?_
    rw [latticeInputProduct_eq, latticeCheckProduct_eq, latticeOutputProduct_eq D input]
    by_cases h : latticeValid D input word <;>
      by_cases ho : latticeOutput D input word = output <;> simp [portGate, h, ho]
  · intro internal _ h
    simp [latticeInputProduct_eq, portGate, h]
  · simp

def latticeContractionSupportEquiv :
    {p : latticeInputs D × latticeOutputs D // latticeContraction D sign p.1 p.2 ≠ 0} ≃
      latticeInputs D := by
  simp only [latticeContraction_eq]
  exact latticeSupportEquiv D sign

end
end Q484.Spectral
