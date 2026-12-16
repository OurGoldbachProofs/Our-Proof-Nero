import Q484.Division.Ramification

namespace Q484.Division

open NumberField

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- At a finite prime of a Galois division field, trivial action on all
field elements by the relative inertia group gives ramification index one. -/
theorem ramificationIdx_one_of_inertia
    (v : Ideal (𝓞 K)) [v.IsMaximal] (w : Ideal (𝓞 L)) [w.IsMaximal] [w.LiesOver v]
    (h : ∀ σ : L ≃ₐ[K] L, (∀ x : 𝓞 L, σ • x - x ∈ w) → ∀ y : L, σ y = y) :
    v.ramificationIdx' w = 1 := by
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing Gal(L/K) (𝓞 K) (𝓞 L) K L
  have he : w.inertia Gal(L/K) = ⊥ := by
    apply bot_unique
    intro σ hσ
    change σ = 1
    exact AlgEquiv.ext (h σ (Ideal.mem_inertia.mp hσ))
  have hv : v ≠ ⊥ := NeZero.ne v
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v w hv,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx v w Gal(L/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) v w,
    he, Subgroup.card_bot]

/-- Relative nonramification outside the specified rational primes (§2). -/
theorem unramifiedOutside_of_inertia (T : Finset ℕ)
    (h : ∀ q : ℕ, q.Prime → q ∉ T →
      ∀ v : Ideal (𝓞 K), v.IsMaximal → v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ w : Ideal (𝓞 L), w.IsMaximal → w.LiesOver v →
          ∀ σ : L ≃ₐ[K] L, (∀ x : 𝓞 L, σ • x - x ∈ w) → ∀ y : L, σ y = y) :
    unramifiedOutside K L T := by
  intro q hq hqT v hv hvq w hw hwv
  exact ramificationIdx_one_of_inertia K L v w (h q hq hqT v hv hvq w hw hwv)

end Q484.Division
