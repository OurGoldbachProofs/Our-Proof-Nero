import Q473Plus.Effect.CandidateActions
import Q473Plus.Effect.LargeGap

namespace Q473Plus.Effect.LargeGap

open Matrix BasisCertificate FiniteReduction Overlattices

def actionTables {k r : ℕ} (Δ : ℕ) [NeZero Δ]
    (T : Fin k → Matrix (Fin r) (Fin r) ℤ) : Finset (Fin k → Matrix (Fin r) (Fin r) ℤ) :=
  actions (fun i => action Δ (T i)) 1 T

theorem cover {R L D : Type*} [Ring R] [AddCommGroup L] [AddCommGroup D]
    [Module R L] [Module R D] {r k Δ : ℕ} [NeZero Δ]
    (b : Fin k → R) (coords : D ≃+ (Fin r → ℤ))
    (T : Fin k → Matrix (Fin r) (Fin r) ℤ)
    (hT : ∀ i z, coords (b i • z) = T i *ᵥ coords z)
    (hm : ∃ u, ∃ hu : u ∈ candidates (fun i => action Δ (T i)),
      ∃ j : L →ₗ[R] D, Function.Injective j ∧
        (subgroup _ u hu).comap (reduce Δ coords) = j.toAddMonoidHom.range) :
    ∃ Y ∈ actionTables Δ T, ∃ E : L ≃+ (Fin r → ℤ), ∀ i x, E (b i • x) = Y i *ᵥ E x := by
  obtain ⟨u, hu, j, hj, he⟩ := hm
  let f := coords.toAddMonoidHom.comp j.toAddMonoidHom
  have hf : Function.Injective f := coords.injective.comp hj
  have im (v : Fin r → ℤ) : reduce Δ (AddEquiv.refl _) v ∈ u ↔ ∃ x, f x = v := by
    obtain ⟨z, rfl⟩ := coords.surjective v
    change z ∈ (subgroup _ u hu).comap (reduce Δ coords) ↔ ∃ x, coords (j x) = coords z
    rw [he]
    simp only [coords.injective.eq_iff]
    rfl
  apply actions_cover _ hu f hf im (by decide : 0 < 1) T (fun i x => b i • x)
  intro i x
  change T i *ᵥ coords (j x) = (1 : ℕ) • coords (j (b i • x))
  rw [one_smul, map_smul, hT]

end Q473Plus.Effect.LargeGap
