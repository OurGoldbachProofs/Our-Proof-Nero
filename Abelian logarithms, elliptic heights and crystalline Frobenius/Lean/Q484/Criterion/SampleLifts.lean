import Q484.Criterion.SampleDenominator
import Q484.Criterion.CommonDenominator
import Q484.Criterion.SplitModulus

namespace Q484.Criterion

open NumberField Q484.Spectral

variable {F J L : Type} [Field F] [NumberField F] [Fintype J]

/-- The finite lifting input of assemble_selected_path follows from
selection in each simultaneous congruence lattice. -/
theorem sample_grid_lifts (q : ℕ) (ξ : F) (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (T : Ideal (RingOfIntegers F) → L → J → F)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (valid : Ideal (RingOfIntegers F) → L → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧ valid v i z)
    (c : Ideal (RingOfIntegers F) → L → F) :
    ∃ lift : Ideal (RingOfIntegers F) → L → F,
      (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, v ≠ m → ∀ i,
        localMultiple (2 ^ q) (sampleDenominator (R m) (T v i) : Set F) (lift v i)) ∧
      (∀ m : Ideal (RingOfIntegers F), m ∈ s → m.IsMaximal → ∀ i,
        localMultiple (2 ^ q) (sampleDenominator (R m) (T m i) : Set F) (ξ * c m i - lift m i)) ∧
      ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  refine selected_grid_lifts q ξ s R (fun m v i => sampleDenominator (R m) (T v i))
    (split_modulus q s R (fun m v (i : L) => sampleDenominator (R m) (T v i)) hs
      (clear_sample_modulus q s R (fun m v (i : L) => sampleDenominator (R m) (T v i)) loc ?_))
    (fun v i => sampleShift q R (T v i)) (fun _ _ _ _ hz m hm => hz m hm) valid select c
  intro v _ i
  obtain ⟨a, ha, h⟩ := common_denominator (T v i)
  refine ⟨a, ha, ?_⟩
  intro m hm j
  obtain ⟨z, hz⟩ := h j
  rw [hz]
  have h1 : (1 : RingOfIntegers F) ∉ m := by
    intro hone
    apply hm.ne_top
    apply top_unique
    intro x _
    simpa using m.mul_mem_left x hone
  simpa using loc m hm z 1 h1

end Q484.Criterion

