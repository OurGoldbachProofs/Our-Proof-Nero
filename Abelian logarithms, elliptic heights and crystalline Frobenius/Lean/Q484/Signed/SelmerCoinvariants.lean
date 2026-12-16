import Q484.Signed.SelmerDual

namespace Q484.Signed

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (D : Type*) [AddCommGroup D] [DivisibleBy D ℤ] (X : B →+ B)

theorem selmerDualRange :
    (selmerDual D X).range = (selmerDual D X.ker.subtype).ker := by
  ext χ
  constructor
  · rintro ⟨ψ, rfl⟩
    change selmerDual D X.ker.subtype (selmerDual D X ψ) = 0
    ext b
    change ψ (X b.val) = 0
    rw [show X b.val = 0 from b.property, map_zero]
  · intro h
    change selmerDual D X.ker.subtype χ = 0 at h
    have hk : X.ker ≤ χ.ker := by
      intro b hb
      exact DFunLike.congr_fun h (⟨b,hb⟩ : X.ker)
    let e := QuotientAddGroup.quotientKerEquivRange X
    let g := (QuotientAddGroup.lift X.ker χ hk).comp e.symm.toAddMonoidHom
    obtain ⟨ψ,hψ⟩ := selmerDual_surjective D X.range.subtype Subtype.val_injective g
    refine ⟨ψ, ?_⟩
    ext b
    have he := DFunLike.congr_fun hψ (e (QuotientAddGroup.mk b))
    change ψ (X b) = _
    change ψ (X b) = QuotientAddGroup.lift X.ker χ hk (e.symm (e (QuotientAddGroup.mk b))) at he
    rw [e.symm_apply_apply] at he
    exact he

/-- Coinvariants of the dual identify with the dual of the invariants. -/
noncomputable def selmerCoinvariants :
    ((B →+ D) ⧸ (selmerDual D X).range) ≃+ (X.ker →+ D) :=
  (QuotientAddGroup.quotientAddEquivOfEq (selmerDualRange D X)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (selmerDual_surjective D
      X.ker.subtype Subtype.val_injective))

@[simp] theorem selmerCoinvariants_mk (χ : B →+ D) (b : X.ker) :
    selmerCoinvariants D X (QuotientAddGroup.mk χ) b = χ b.val := rfl

/-- Lines 3665–3688. Dualize the signed restriction into the invariants. -/
theorem selmerCoinvariants_surjective (i : A →+ X.ker) (hi : Function.Injective i) :
    Function.Surjective ((selmerDual D i).comp (selmerCoinvariants D X).toAddMonoidHom) :=
  (selmerDual_surjective D i hi).comp (selmerCoinvariants D X).surjective

end Q484.Signed
