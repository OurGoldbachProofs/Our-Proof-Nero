import Q484.Height.ColumnMinimal
import Q484.Division.Inertia

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  (N : ℕ) (q : fieldRows G Ω)

theorem columnMinimal_fixed (τ : Ω ≃ₐ[K] Ω)
    (hG : ∀ y : fieldRows G Ω, N • y = N • q → τ • y = y)
    (hB : ∀ y : fieldRows B Ω, N • y = 0 → τ • y = y)
    (x : Ω) (hx : x ∈ columnMinimal K Ω G B N q) : τ x = x := by
  let A := markedStabilizer K Ω N q
  let C := markedStabilizer K Ω N (0 : fieldRows B Ω)
  have h : columnMinimal K Ω G B N q ≤ fixedField (A ⊓ C) := by
    apply sup_le
    · intro z hz
      exact (mem_fixedField_iff (A ⊓ C) z).mpr fun σ hσ =>
        (mem_fixedField_iff A z).mp hz σ hσ.1
    · intro z hz
      exact (mem_fixedField_iff (A ⊓ C) z).mpr fun σ hσ =>
        (mem_fixedField_iff C z).mp hz σ hσ.2
  exact (mem_fixedField_iff (A ⊓ C) x).mp (h hx) τ
    ⟨mem_markedStabilizer.mpr hG, mem_markedStabilizer.mpr
      (fun y hy => hB y (by simpa using hy))⟩

variable [NumberField K]

theorem columnMinimal_unramified (L : IntermediateField K Ω) [NumberField L] [IsGalois K L]
    (he : L = columnMinimal K Ω G B N q) (T : Finset ℕ)
    (fix : ∀ p : ℕ, p.Prime → p ∉ T →
      ∀ v : Ideal (𝓞 K), v.IsMaximal → v.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ w : Ideal (𝓞 L), w.IsMaximal → w.LiesOver v →
      ∀ σ : L ≃ₐ[K] L, (∀ x : 𝓞 L, σ • x - x ∈ w) →
      ∃ τ : Ω ≃ₐ[K] Ω, (∀ x : L, τ (x : Ω) = (σ x : Ω)) ∧
        (∀ y : fieldRows G Ω, N • y = N • q → τ • y = y) ∧
        (∀ y : fieldRows B Ω, N • y = 0 → τ • y = y)) :
    unramifiedOutside K L T := by
  apply unramifiedOutside_of_inertia
  intro p hp hpT v hv hvp w hw hwv σ hσ x
  obtain ⟨τ, ht, hG, hB⟩ := fix p hp hpT v hv hvp w hw hwv σ hσ
  apply Subtype.ext
  exact (ht x).symm.trans (columnMinimal_fixed G B N q τ hG hB x (he ▸ x.property))

end Q484.Height
