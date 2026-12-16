import Mathlib

namespace Q484.Signed

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Lines 3826–3830. If the trace vanishes, a trace-zero scalar
    changes an anti-invariant vector into a nonzero invariant one. -/
theorem cmDescent (σ : K ≃+* K) (τ : V →+ V) (hinv : Function.Involutive τ)
    (hsemi : ∀ (c : K) (v : V), τ (c • v) = σ c • τ v)
    (z : K) (hz : z ≠ 0) (hσ : σ z = -z) (x : V) (hx : x ≠ 0) :
    (x + τ x ≠ 0 ∧ τ (x + τ x) = x + τ x) ∨
    (z • x ≠ 0 ∧ τ (z • x) = z • x) := by
  by_cases h : x + τ x = 0
  · have ht : τ x = -x := add_left_cancel (h.trans (add_neg_cancel x).symm)
    right
    refine ⟨smul_ne_zero hz hx, ?_⟩
    rw [hsemi, hσ, ht, neg_smul, smul_neg, neg_neg]
  · left
    exact ⟨h, by rw [map_add, hinv x, add_comm]⟩

/-- For each pair the vector space models K-defined quasi-homomorphisms.
    Equal characters supply the composite of one isogeny with the inverse
    of the other. Distinct rational isogeny classes have no fixed vector. -/
theorem cmCharacterInjective {ι C : Type*} (χ : ι → C)
    (H : ι → ι → Type*) [∀ i j, AddCommGroup (H i j)] [∀ i j, Module K (H i j)]
    (σ : K ≃+* K) (z : K) (hz : z ≠ 0) (hσ : σ z = -z)
    (τ : ∀ i j, H i j →+ H i j)
    (hinv : ∀ i j, Function.Involutive (τ i j))
    (hsemi : ∀ i j (c : K) (v : H i j), τ i j (c • v) = σ c • τ i j v)
    (hcomp : ∀ i j, χ i = χ j → ∃ x : H i j, x ≠ 0)
    (hfix : ∀ i j, i ≠ j → ∀ v : H i j, τ i j v = v → v = 0) :
    Function.Injective χ := by
  intro i j he
  by_contra hne
  obtain ⟨x, hx⟩ := hcomp i j he
  rcases cmDescent σ (τ i j) (hinv i j) (hsemi i j) z hz hσ x hx with
    ⟨hn, heq⟩ | ⟨hn, heq⟩
  · exact hn (hfix i j hne _ heq)
  · exact hn (hfix i j hne _ heq)

end Q484.Signed
