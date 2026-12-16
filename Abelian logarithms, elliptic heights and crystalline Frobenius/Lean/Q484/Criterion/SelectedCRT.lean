import Q484.Criterion.LocalCRT

namespace Q484.Criterion
open NumberField Q484.Spectral
open scoped nonZeroDivisors

variable {F L : Type} [Field F] [NumberField F]

/-- Choose all archimedean representatives in the finite CRT classes. -/
theorem selected_grid_lifts (q : ℕ) (ξ : F) (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (D : ∀ m : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → L → Submodule (R m) F)
    (splitModulus : ∀ v ∈ s, ∀ i : L, ∀ b : (RingOfIntegers F)⁰,
      ∃ I J : Ideal (RingOfIntegers F), I ⊔ J = ⊤ ∧
        (∀ x ∈ I, localMultiple (2 ^ q) (D v v i : Set F)
          (algebraMap (RingOfIntegers F) F x / algebraMap (RingOfIntegers F) F b.val)) ∧
        (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → v ≠ m → ∀ y ∈ J,
          localMultiple (2 ^ q) (D m v i : Set F)
            (algebraMap (RingOfIntegers F) F y / algebraMap (RingOfIntegers F) F b.val)))
    (Λ : Ideal (RingOfIntegers F) → L → AddSubgroup F)
    (hΛ : ∀ v ∈ s, ∀ i, ∀ z ∈ Λ v i, ∀ m : Ideal (RingOfIntegers F), m.IsMaximal →
      localMultiple (2 ^ q) (D m v i : Set F) z)
    (valid : Ideal (RingOfIntegers F) → L → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ Λ v i ∧ valid v i z)
    (c : Ideal (RingOfIntegers F) → L → F) :
    ∃ lift : Ideal (RingOfIntegers F) → L → F,
      (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, v ≠ m → ∀ i,
        localMultiple (2 ^ q) (D m v i : Set F) (lift v i)) ∧
      (∀ m : Ideal (RingOfIntegers F), m ∈ s → m.IsMaximal → ∀ i,
        localMultiple (2 ^ q) (D m m i : Set F) (ξ * c m i - lift m i)) ∧
      ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  classical
  obtain ⟨x,hx,hc⟩ := finite_grid_lifts q ξ s R D splitModulus c
  choose z hz using fun v hv i => select v hv i (x v i)
  refine ⟨fun v i => if h : v ∈ s then z v h i else 0, ?_, ?_, ?_⟩
  · intro m hm v hv hne i
    simp only [dite_eq_left hv]
    obtain ⟨a,ha,ea⟩ := hx m hm v hv hne i
    obtain ⟨b,hb,eb⟩ := hΛ v hv i _ (hz v hv i).1 m hm
    exact ⟨a+b, (D m v i).add_mem ha hb, by rw [mul_add, ← ea, ← eb]; abel⟩
  · intro m hs hm i
    simp only [dite_eq_left hs]
    obtain ⟨a,ha,ea⟩ := hc m hs hm i
    obtain ⟨b,hb,eb⟩ := hΛ m hs i _ (hz m hs i).1 m hm
    exact ⟨a-b, (D m m i).sub_mem ha hb, by rw [mul_sub, ← ea, ← eb]; abel⟩
  · intro v hv i
    simp only [dite_eq_left hv]
    exact (hz v hv i).2

end Q484.Criterion
