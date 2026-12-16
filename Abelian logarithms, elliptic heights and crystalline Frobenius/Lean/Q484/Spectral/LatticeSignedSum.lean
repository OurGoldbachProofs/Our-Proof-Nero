import Q484.Spectral.LatticeCellProduct

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] LatticePorts.positive

variable {r R : ℕ} {g : Fin r → ℝ} {A : Type*} (D : A → LatticePorts r R g)

abbrev latticeFillings := latticeInputs D × latticeWords D × latticeLegs D

instance latticeFillingsFintype [Fintype A] : Fintype (latticeFillings D) := by
  letI : Fintype (latticeInputs D) := inferInstance
  letI : Fintype (latticeWords D) := inferInstance
  letI : Fintype (latticeLegs D) := inferInstance
  unfold latticeFillings
  infer_instance

variable [Fintype A] {L : Type*} [Fintype L]
  (sign : latticeInputs D → latticeWords D → latticeLegs D → L → Bool)

/-- Integer weight outside all ideal cell factors, in matrix row-column order. -/
def latticeSignedCoeff (output : latticeOutputs D) (input : latticeInputs D)
    (i : latticeFillings D) : ℤ :=
  if latticeFreeProduct D i.1 i.2.2 = 1 ∧ latticeInputProduct D i.1 input = 1 ∧
      latticeIndependentChecks D i.2.1 i.2.2 = 1 ∧ latticeOutputProduct D i.2.1 output = 1
  then ∏ l, if sign i.1 i.2.1 i.2.2 l then (-1 : ℤ) else 1
  else 0

private theorem gate_eq_one (p : Prop) : portGate p = 1 ↔ p := by
  by_cases hp : p <;> simp [portGate, hp]

private theorem gate_mul (p q : Prop) : portGate p * portGate q = portGate (p ∧ q) := by
  by_cases hp : p <;> simp [portGate, hp]

theorem latticeSignedCoeff_cast (output : latticeOutputs D) (input : latticeInputs D)
    (i : latticeFillings D) :
    (latticeSignedCoeff D sign output input i : ℂ) =
      latticeFreeProduct D i.1 i.2.2 *
        (latticeInputProduct D i.1 input * latticeIndependentChecks D i.2.1 i.2.2 *
          latticeOutputProduct D i.2.1 output *
          (∏ l, if sign i.1 i.2.1 i.2.2 l then (-1 : ℂ) else 1)) := by
  unfold latticeSignedCoeff
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  simp only [latticeFreeProduct, latticeInputProduct, latticeIndependentChecks,
    latticeOutputProduct, prod_portGate, gate_eq_one, gate_mul, and_assoc]
  split
  · rename_i h
    rw [portGate, if_pos h, one_mul]
    simp [Int.cast_prod]
  · rename_i h
    rw [portGate, if_neg h, zero_mul, Int.cast_zero]

/-- The full signed entry in the form used on the left of sweepNetworkErrors. -/
theorem latticeRawContraction_signed (input : latticeInputs D) (output : latticeOutputs D)
    {N : ℕ} (e : Fin (R * N) ≃ LatticeCell r R)
    (E Z G : latticeFillings D → Fin (R * N) → ℝ)
    (h : ∀ i j, latticeCellY D i.2.1 i.2.2 (e j) =
      ((E i j + (Z i j + G i j) : ℝ) : ℂ)) :
    latticeRawContraction D sign input output =
      ((∑ i : latticeFillings D, (latticeSignedCoeff D sign output input i : ℝ) *
        ∏ j, (E i j + (Z i j + G i j)) : ℝ) : ℂ) := by
  unfold latticeRawContraction
  simp only [Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  refine Finset.sum_congr rfl fun internal _ => Finset.sum_congr rfl fun word _ =>
    Finset.sum_congr rfl fun legs _ => ?_
  let i : latticeFillings D := (internal, word, legs)
  rw [latticeCopyProduct_split D internal word legs e (E i) (Z i) (G i) (h i),
    latticeSignedCoeff_cast]
  exact mul_right_comm _ _ _

end
end Q484.Spectral
