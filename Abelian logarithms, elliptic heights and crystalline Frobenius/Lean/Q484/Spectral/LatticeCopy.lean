import Q484.Spectral.LatticeContraction

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] LatticePorts.positive

variable {r R : ℕ} {g : Fin r → ℝ} {A : Type*} (D : A → LatticePorts r R g)

/-- Independent symbols on all nondistinguished check legs, including
those incident to the free input boundary. -/
abbrev latticeLegs :=
  ∀ a : A, Fin (R ^ 3) → ↥(reachedChecks R (D a).sites) →
    ↥((D a).sites.erase (D a).star) → ZMod (D a).m

def latticeCopiedLegs (internal : latticeInputs D) (word : latticeWords D) :
    latticeLegs D :=
  fun a k y j =>
    (latticeSource (D a).m g (D a).mem (D a).largest (internal a k) y j).elim
      id (fun z => word a k z.val)

variable [Fintype A]

def latticeCopyProduct (internal : latticeInputs D) (word : latticeWords D)
    (legs : latticeLegs D) : ℂ :=
  ∏ a, ∏ k, ∏ y, ∏ j, portGate
    (legs a k y j = latticeCopiedLegs D internal word a k y j)

def latticeIndependentChecks (word : latticeWords D) (legs : latticeLegs D) : ℂ :=
  ∏ a, ∏ k, ∏ y, portGate
    ((D a).outCheck k y ((D a).outCell k y (word a k y)) +
      (∑ j : ↥((D a).sites.erase (D a).star),
        (D a).inCheck k y j ((D a).inCell k y j (legs a k y j))) = 0)

theorem latticeCopyProduct_eq (internal : latticeInputs D) (word : latticeWords D)
    (legs : latticeLegs D) :
    latticeCopyProduct D internal word legs =
      portGate (legs = latticeCopiedLegs D internal word) := by
  simp only [latticeCopyProduct, prod_portGate, funext_iff]

theorem latticeCopy_sum (internal : latticeInputs D) (word : latticeWords D)
    (weight : latticeLegs D → ℂ) :
    (∑ legs, latticeCopyProduct D internal word legs * weight legs) =
      weight (latticeCopiedLegs D internal word) := by
  rw [Finset.sum_eq_single (latticeCopiedLegs D internal word)]
  · simp [latticeCopyProduct_eq, portGate]
  · intro legs _ h
    simp [latticeCopyProduct_eq, portGate, h]
  · simp

variable {L : Type*} [Fintype L]
  (sign : latticeInputs D → latticeWords D → latticeLegs D → L → Bool)

/-- The signs may depend on every independently assigned leg. -/
def latticeRawContraction (input : latticeInputs D) (output : latticeOutputs D) : ℂ :=
  ∑ internal : latticeInputs D, ∑ word : latticeWords D, ∑ legs : latticeLegs D,
    latticeCopyProduct D internal word legs *
      (latticeInputProduct D internal input * latticeIndependentChecks D word legs *
        latticeOutputProduct D word output *
        (∏ l, if sign internal word legs l then (-1 : ℂ) else 1))

theorem latticeRawContraction_eq (input : latticeInputs D) (output : latticeOutputs D) :
    latticeRawContraction D sign input output =
      latticeContraction D (fun i w => sign i w (latticeCopiedLegs D i w)) input output := by
  unfold latticeRawContraction latticeContraction
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  exact latticeCopy_sum D i w (fun legs =>
    latticeInputProduct D i input * latticeIndependentChecks D w legs *
      latticeOutputProduct D w output *
      (∏ l, if sign i w legs l then (-1 : ℂ) else 1))

def latticeRawSupportEquiv :
    {p : latticeInputs D × latticeOutputs D // latticeRawContraction D sign p.1 p.2 ≠ 0} ≃
      latticeInputs D := by
  simp only [latticeRawContraction_eq]
  exact latticeContractionSupportEquiv D (fun i w => sign i w (latticeCopiedLegs D i w))

end
end Q484.Spectral
