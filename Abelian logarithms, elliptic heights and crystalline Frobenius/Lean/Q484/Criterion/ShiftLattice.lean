import Q484.Criterion.SampleDenominator
import Q484.Local.TraceIntegral

namespace Q484.Criterion

open NumberField

variable {F J : Type} [Field F] [NumberField F]

/-- Coordinate description of the precise global lattice of permissible
shifts. No common denominator has to be increased to obtain this lattice. -/
theorem sampleShift_iff (q : ℕ) (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (incl : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ y : RingOfIntegers F,
      algebraMap (RingOfIntegers F) F y ∈ R M)
    (T : J → F) (z : F) :
    z ∈ sampleShift q R T ↔ ∀ j, ∃ y : RingOfIntegers F,
      z * T j = 2 ^ q * algebraMap (RingOfIntegers F) F y := by
  constructor
  · intro hz j
    apply Q484.Local.principal_local_global (R := RingOfIntegers F)
    intro M hm
    obtain ⟨x, hx, eq⟩ := hz M hm
    obtain ⟨b,hb,y,hy⟩ := frac M hm (x * T j) (hx j)
    refine ⟨b,hb,y,?_⟩
    rw [eq, ← hy]
    ring
  · intro h M hm
    have hn : (2 : F) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
    refine ⟨z / 2 ^ q, ?_, by field_simp⟩
    intro j
    obtain ⟨y,hy⟩ := h j
    rw [div_mul_eq_mul_div, hy, mul_div_cancel_left₀ _ hn]
    exact incl M hm y

end Q484.Criterion


