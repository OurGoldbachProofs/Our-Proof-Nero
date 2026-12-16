import Q484.Signed.SelmerCoinvBase

namespace Q484.Signed

private theorem quotient_module {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (W : Submodule R M) (H : AddSubgroup M) (he : W.toAddSubgroup = H) :
    ∃ _ : Module R (M ⧸ H), ∃ π : M →ₗ[R] M ⧸ H, ∀ χ, π χ = QuotientAddGroup.mk χ := by
  subst H
  exact ⟨(inferInstance : Module R (M ⧸ W)), W.mkQ, fun _ => rfl⟩

/-- The discrete quotient carries the module structure induced by
the linear action on characters. -/
theorem dualCoinv_module {p : ℕ} [Fact p.Prime] {B : Type*} [AddCommGroup B]
    [Module ℤ_[p] (KummerChar B)] (X : B →+ B) (E : Module.End ℤ_[p] (KummerChar B))
    (hE : ∀ χ, E χ = χ.comp X) :
    ∃ _ : Module ℤ_[p] (dualCoinv X),
      ∃ π : KummerChar B →ₗ[ℤ_[p]] dualCoinv X, ∀ χ, π χ = QuotientAddGroup.mk χ := by
  let W : Submodule ℤ_[p] (KummerChar B) :=
    { (selmerDual (AddCircle (1 : ℚ)) X).range with
      smul_mem' := by
        rintro a _ ⟨χ, rfl⟩
        refine ⟨a • χ, ?_⟩
        change (a • χ).comp X = a • χ.comp X
        rw [← hE, ← hE, map_smul] }
  exact quotient_module W (selmerDual (AddCircle (1 : ℚ)) X).range rfl

end Q484.Signed
