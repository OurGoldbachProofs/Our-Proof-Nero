import Q473Plus.Effect.CandidateActions
import Q473Plus.Effect.SmallGap

namespace Q473Plus.Effect.SmallGap

open Matrix BasisCertificate FiniteReduction

def matrixOf {k r : ℕ} (T : Fin k × Fin r × Fin r → ℤ) (i : Fin k) :
    Matrix (Fin r) (Fin r) ℤ := Matrix.of fun u v => T (i, u, v)

def actionTables (k r M : ℕ) : Finset (Fin k → Matrix (Fin r) (Fin r) ℤ) :=
  (Finset.range (r ^ r)).biUnion fun b =>
    (ActionBox.box k r M (b + 1)).biUnion fun T =>
      actions (trivial (b + 1) r) (b + 1) (matrixOf T)

theorem cover {L : Type*} [AddCommGroup L] {k r M b : ℕ}
    (T : Fin k × Fin r × Fin r → ℤ)
    (j : L →+ (Fin r → ℤ)) (inj : Function.Injective j)
    (A : Fin k → L → L)
    (compat : ∀ i x, matrixOf T i *ᵥ j x = (b + 1) • j (A i x))
    (hm : ∃ t, ∃ ht : t ∈ Overlattices.candidates (trivial (b + 1) r),
      (⟨b, T, t⟩ ∈ models k r M) ∧
      (Overlattices.subgroup _ t ht).comap (reduce (b + 1) (AddEquiv.refl _)) = j.range) :
    ∃ Y ∈ actionTables k r M, ∃ E : L ≃+ (Fin r → ℤ),
      ∀ i x, E (A i x) = Y i *ᵥ E x := by
  obtain ⟨t, ht, hmodel, he⟩ := hm
  have im (v : Fin r → ℤ) : reduce (b + 1) (AddEquiv.refl _) v ∈ t ↔ ∃ x, j x = v := by
    change v ∈ (Overlattices.subgroup _ t ht).comap (reduce (b + 1) (AddEquiv.refl _)) ↔ v ∈ j.range
    rw [he]
  obtain ⟨Y, hY, hE⟩ := actions_cover _ ht j inj im (Nat.succ_pos b) (matrixOf T) A compat
  obtain ⟨hb, hp⟩ := Finset.mem_sigma.mp hmodel
  exact ⟨Y, Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_biUnion.mpr
    ⟨T, (Finset.mem_product.mp hp).1, hY⟩⟩, hE⟩

end Q473Plus.Effect.SmallGap
