import Q484.Criterion.SelectedCRT

namespace Q484.Criterion

open NumberField Q484.Spectral

variable {F J : Type} [Field F] [NumberField F]

/-- The full module clearing a sample in the given local ring. -/
def sampleDenominator (R : Subring F) (T : J → F) : Submodule R F where
  carrier := {x | ∀ j, x * T j ∈ R}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro x y hx hy j
    rw [add_mul]
    exact R.add_mem (hx j) (hy j)
  smul_mem' := by
    intro r x hx j
    change (r.val * x) * T j ∈ R
    rw [mul_assoc]
    exact R.mul_mem r.property (hx j)

/-- The simultaneous congruence lattice for one sample. -/
def sampleShift (q : ℕ) (R : Ideal (RingOfIntegers F) → Subring F)
    (T : J → F) : AddSubgroup F where
  carrier := {x | ∀ m : Ideal (RingOfIntegers F), m.IsMaximal →
    localMultiple (2 ^ q) (sampleDenominator (R m) T : Set F) x}
  zero_mem' := by
    intro m _
    exact ⟨0, (sampleDenominator (R m) T).zero_mem, by simp⟩
  add_mem' := by
    intro x y hx hy m hm
    obtain ⟨a,ha,ea⟩ := hx m hm
    obtain ⟨b,hb,eb⟩ := hy m hm
    exact ⟨a+b, (sampleDenominator (R m) T).add_mem ha hb, by rw [mul_add, ea, eb]⟩
  neg_mem' := by
    intro x hx m hm
    obtain ⟨a,ha,ea⟩ := hx m hm
    exact ⟨-a, (sampleDenominator (R m) T).neg_mem ha, by rw [mul_neg, ea]⟩

end Q484.Criterion
