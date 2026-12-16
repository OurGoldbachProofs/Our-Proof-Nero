import Q484.Division.Restrict

namespace Q484.Mixed

open NumberField Q484.Division

/-- Inertia fixes the unramified subfield pointwise, inside F itself. -/
theorem inertia_fixes_subfield {K Ω : Type*} [Field K] [Field Ω]
    [NumberField K] [Algebra K Ω]
    (D F : IntermediateField K Ω) [NumberField D] [NumberField F] [Normal K D]
    (hDF : D ≤ F) (S : Finset ℕ) (hu : unramifiedOutside K D S)
    (q : ℕ) (hq : q.Prime) (hqS : q ∉ S)
    (v : Ideal (𝓞 K)) (hv : v.IsMaximal) (hvq : v.LiesOver (Ideal.span {(q : ℤ)}))
    (w : Ideal (𝓞 F)) (hw : w.IsMaximal) (hwv : w.LiesOver v)
    (σ : F ≃ₐ[K] F) (hσ : ∀ x : 𝓞 F, σ • x - x ∈ w)
    (x : F) (hx : (x : Ω) ∈ D) : σ x = x := by
  have : IsGalois K D := ⟨⟩
  let : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
  have : IsScalarTower K D F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he := hu q hq hqS v hv hvq (w.under (𝓞 D)) inferInstance inferInstance
  have ht := inertia_eq_one_of_index_one v (w.under (𝓞 D)) he
    (σ.restrictNormal D) (restrict_inertia (D := D) w σ hσ)
  let a : D := ⟨x.val, hx⟩
  change σ (algebraMap D F a) = algebraMap D F a
  rw [← AlgEquiv.restrictNormal_commutes, ht]
  rfl

end Q484.Mixed
