import Q484.Local.DualOpen

open AlgebraicGeometry CategoryTheory TrivSqZeroExt

namespace Q484.Local
noncomputable section
universe u
variable {X : Scheme.{u}} {U : X.Opens}

set_option backward.isDefEq.respectTransparency false in
theorem affineCharacter {R : CommRingCat.{u}} (hU : IsAffineOpen U)
    (f : Spec R ⟶ X) (h : Set.range f ⊆ U) :
    ∃ φ : Γ(X, U) ⟶ R, Spec.map φ ≫ hU.fromSpec = f := by
  have he : ⊤ ≤ f ⁻¹ᵁ U := fun x _ => h (Set.mem_range_self x)
  refine ⟨f.appLE U ⊤ he ≫ (Scheme.ΓSpecIso R).hom, ?_⟩
  rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec f hU
    (isAffineOpen_top _) he, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/- Infinitesimal motions of an affine open never leave that open.
The induced map of sections reduces to the identity on the zero section. -/
set_option backward.isDefEq.respectTransparency false in
theorem dualSections (hU : IsAffineOpen U)
    (f : Spec (CommRingCat.of (DualNumber Γ(X, U))) ⟶ X)
    (h : dualZeroSection Γ(X, U) ≫ f = hU.fromSpec) :
    ∃ φ : Γ(X, U) ⟶ CommRingCat.of (DualNumber Γ(X, U)),
      Spec.map φ ≫ hU.fromSpec = f ∧ ∀ a, (φ a).fst = a := by
  have hf : Set.range f ⊆ U := by
    apply dual_open_range f U
    rw [h]
    exact hU.range_fromSpec.subset
  obtain ⟨φ, hφ⟩ := affineCharacter hU f hf
  refine ⟨φ, hφ, ?_⟩
  have hi : φ ≫ CommRingCat.ofHom (fstHom Γ(X, U) Γ(X, U) Γ(X, U)).toRingHom =
      𝟙 (Γ(X, U)) := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, hφ, Spec.map_id]
    exact h.trans (Category.id_comp hU.fromSpec).symm
  intro a
  exact congrArg (fun ψ : Γ(X, U) ⟶ Γ(X, U) => ψ a) hi

end
end Q484.Local


