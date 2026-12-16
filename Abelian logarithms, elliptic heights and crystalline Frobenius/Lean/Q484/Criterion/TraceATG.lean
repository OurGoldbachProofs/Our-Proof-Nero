import Q484.Spectral.ATG

namespace Q484.Criterion

open NumberField Q484.Spectral

variable {J F : Type*} [Fintype J] [Field F] [NumberField F]

/-- Supply the ATG inequality in TraceData from the fixed-site comparison.
The local divisibility hypothesis concerns every entry of the trace. -/
theorem traceData_atg (Y Z : J → ℝ) (X : J → F) (P : (J → ℝ) → ℝ)
    (diam delta t ideal : ℝ) (hY : P Y = t * ideal)
    (cmp : twoErrorAt Y P diam delta) (b q : ℕ) (hq : 0 < q)
    (hZ : ∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ u : RingOfIntegers F, u ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F u * r = algebraMap (RingOfIntegers F) F y)
    (hx : ∀ j, ∀ M : Ideal (RingOfIntegers F), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set F) (X j))
    (r : ℝ)
    (hr : r = frob (Y - Z - fun j => (Algebra.trace ℚ F (X j) : ℝ)) / frob Y)
    (hs : Real.log (1 + 3*r) / Real.log 2 + (b : ℝ) / (b + (q : ℝ)) < 1) :
    Z ≠ 0 →
      (1 - (Real.log (1 + 3*r) / Real.log 2 + (b : ℝ) / (b + (q : ℝ)))) *
        (t * ideal) - P Z ≤
      (Real.log (1 + 3*r) / Real.log 2 + (b : ℝ) / (b + (q : ℝ))) *
        (diam * (Real.log (Fintype.card J) / Real.log 2)) +
        delta * (Real.log 3 / Real.log 2) := by
  intro hn
  subst r
  rw [← hY]
  exact cmp Z (fun j => (Algebra.trace ℚ F (X j) : ℝ)) b q hq hn hZ
    (fun j => traceFromLocalRings q (X j) R frac (hx j)) hs

end Q484.Criterion
