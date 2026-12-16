import Q484.Local.EmbeddingWeight

namespace Q484.Readout
open Module NumberField

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The fibre over a specified embedding, without choosing an ambient
F-algebra instance on the complex numbers. -/
abbrev fixedExtensions (σ : F →+* ℂ) (K : Type*) [Field K] [Algebra F K] :=
  {τ : K →+* ℂ // τ.comp (algebraMap F K) = σ}

def fixedExtensionsEquiv (σ : F →+* ℂ) (K : Type*) [Field K] [Algebra F K] :
    letI := σ.toAlgebra
    fixedExtensions σ K ≃ (K →ₐ[F] ℂ) := by
  letI := σ.toAlgebra
  exact {
    toFun := fun τ => { τ.val with commutes' := fun x => DFunLike.congr_fun τ.property x }
    invFun := fun φ => ⟨φ.toRingHom, RingHom.ext fun x => φ.commutes x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Lines 1109–1119. The chosen fibre is nonempty, of the full relative
degree, and disjoint from its conjugate. -/
theorem fixedExtensions_spec [NumberField F] [NumberField K] [FiniteDimensional F K]
    (σ : F →+* ℂ) (i : F) (hi : i ^ 2 = -1) :
    Nonempty (fixedExtensions σ K) ∧
    Nat.card (fixedExtensions σ K) = finrank F K ∧
    finrank ℚ K = finrank F K * finrank ℚ F ∧
    ∀ φ ψ : fixedExtensions σ K, ComplexEmbedding.conjugate φ.val ≠ ψ.val := by
  letI := σ.toAlgebra
  have hc : Nat.card (fixedExtensions σ K) = finrank F K := by
    rw [Nat.card_congr (fixedExtensionsEquiv σ K), Nat.card_eq_fintype_card, AlgHom.card]
  have hp : 0 < Nat.card (fixedExtensions σ K) := hc.symm ▸ (finrank_pos : 0 < finrank F K)
  refine ⟨(Nat.card_pos_iff.mp hp).1, hc, ?_, ?_⟩
  · rw [mul_comm, finrank_mul_finrank]
  · intro φ ψ
    exact Q484.Local.prolongations_not_conjugate i hi
      (fixedExtensionsEquiv σ K φ) (fixedExtensionsEquiv σ K ψ)

end Q484.Readout

