import Q484.Curve.Hits
import Q484.Curve.Order

namespace Q484.Curve

variable {ι K E : Type*} [Fintype ι] [Field K] [CharZero K]
    [AddCommGroup E] [Module K E]

/-- Numerical data supplied by a dominant incidence projection over a curve.
The index set consists of the deficient blocks only. -/
def DominantCurveIncidence (r a s : ι → ℕ) : Prop :=
  (∀ i, s i ≤ r i) ∧ ∃ d : ℕ, (∑ i, r i * (a i - r i)) ≤ d ∧
    d ≤ (∑ i, (r i - s i) * (a i - r i)) + 1

def ExactIntegralOrder (V : Submodule K E) (c : ℕ → E) (n : ℕ) : Prop :=
  annihilatorIdeal V c ≤ vanishingSeries K n ∧
    ¬ annihilatorIdeal V c ≤ vanishingSeries K (n + 1)

/-- §12, lines 4647–4657. The geometric input concerns only the value
of the differential, without hypotheses on higher Taylor terms. -/
theorem local_simple_of_codimension (V : Submodule K E) (c : ℕ → E)
    (hzero : c 0 ∈ V) (r a s : ι → ℕ)
    (hvalue : differentialCoeffs c 0 ∈ V → DominantCurveIncidence r a s)
    (hcodim : 2 ≤ ∑ i, s i * (a i - r i)) :
    ExactIntegralOrder V c 1 := by
  apply annihilator_ideal_order
  rw [annihilator_order_iff]
  constructor
  · intro i hi
    rw [show i = 0 by omega]
    exact hzero
  · intro h
    obtain ⟨hs, d, hd, hf⟩ := hvalue ((differential_mem_iff V c 0).mpr h)
    exact (by decide : ¬ (2 : ℕ) ≤ 1)
      (hcodim.trans (hits_incidence_bound r a s d hs hd hf))

/-- §12, lines 4623–4668. The two incidence inputs are for the row
spaces of the value and of the value together with its first derivative. -/
theorem local_hits_order (V : Submodule K E) (c : ℕ → E)
    (hzero : c 0 ∈ V) (r a s jet : ι → ℕ)
    (hvalue : differentialCoeffs c 0 ∈ V → DominantCurveIncidence r a s)
    (hjet : differentialCoeffs c 0 ∈ V → differentialCoeffs c 1 ∈ V →
      DominantCurveIncidence r a jet)
    (i : ι) (hi : r i < a i) (hne : 0 < jet i)
    (hderiv : 2 ≤ a i → 2 ≤ jet i) :
    (ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2) ∧
      (2 ≤ ∑ j, s j * (a j - r j) → ExactIntegralOrder V c 1) := by
  refine ⟨?_, local_simple_of_codimension V c hzero r a s hvalue⟩
  by_cases h : c 1 ∈ V
  · right
    apply annihilator_ideal_order
    rw [annihilator_order_iff]
    constructor
    · intro j hj
      interval_cases j
      · exact hzero
      · exact h
    · intro h2
      obtain ⟨hs, d, hd, hf⟩ := hjet ((differential_mem_iff V c 0).mpr h)
        ((differential_mem_iff V c 1).mpr h2)
      exact hits_jet_obstruction r a jet d hs hd hf i hi hne hderiv
  · left
    apply annihilator_ideal_order
    rw [annihilator_order_iff]
    refine ⟨?_, h⟩
    intro j hj
    rw [show j = 0 by omega]
    exact hzero

/-- §12, lines 4670–4675. The equal block widths and the two dimension
identities come from scalar extension of the division algebra modules. -/
theorem local_simple_rational (V : Submodule K E) (c : ℕ → E)
    (hzero : c 0 ∈ V) (n b m g rank : ℕ) (s : ι → ℕ)
    (hg : g = Fintype.card ι * n * (b * n))
    (hr : rank = Fintype.card ι * n * (m * n))
    (hgap : rank + 2 ≤ g) (hs : ∀ i, 1 ≤ s i)
    (hvalue : differentialCoeffs c 0 ∈ V →
      DominantCurveIncidence (fun _ => m * n) (fun _ => b * n) s) :
    ExactIntegralOrder V c 1 :=
  local_simple_of_codimension V c hzero (fun _ => m * n) (fun _ => b * n) s hvalue
    (hits_simple_threshold n b m g rank s hg hr hgap hs)

end Q484.Curve
