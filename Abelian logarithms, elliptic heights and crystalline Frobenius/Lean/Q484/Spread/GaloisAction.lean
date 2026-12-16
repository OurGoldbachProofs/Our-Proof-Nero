import Q484.Spread.Group

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Spread
noncomputable section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev galoisBase (σ : K ≃ₐ[F] K) : Spec (.of K) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)

@[reassoc]
theorem galoisBase_comp (σ : K ≃ₐ[F] K) :
    galoisBase σ ≫ fieldSpecMap F K = fieldSpecMap F K := by
  unfold galoisBase fieldSpecMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun a => σ.commutes a)))

theorem galoisBase_one : galoisBase (1 : K ≃ₐ[F] K) = 𝟙 _ :=
  Spec.map_id (CommRingCat.of K)

theorem galoisBase_mul (σ τ : K ≃ₐ[F] K) :
    galoisBase (σ * τ) = galoisBase σ ≫ galoisBase τ :=
  Spec.map_comp (CommRingCat.ofHom τ.toRingEquiv.toRingHom)
    (CommRingCat.ofHom σ.toRingEquiv.toRingHom)

variable (X : Over (Spec (.of F)))

private def actionMap (σ : K ≃ₐ[F] K) : (baseChange K X).left ⟶ (baseChange K X).left :=
  pullback.lift (pullback.fst X.hom (fieldSpecMap F K))
    (pullback.snd X.hom (fieldSpecMap F K) ≫ galoisBase σ)
    (by rw [Category.assoc, galoisBase_comp, pullback.condition])

private theorem actionMap_fst (σ : K ≃ₐ[F] K) :
    actionMap X σ ≫ pullback.fst X.hom (fieldSpecMap F K) =
      pullback.fst X.hom (fieldSpecMap F K) := pullback.lift_fst _ _ _

private theorem actionMap_snd (σ : K ≃ₐ[F] K) :
    actionMap X σ ≫ pullback.snd X.hom (fieldSpecMap F K) =
      pullback.snd X.hom (fieldSpecMap F K) ≫ galoisBase σ := pullback.lift_snd _ _ _

private theorem actionMap_one : actionMap X (1 : K ≃ₐ[F] K) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [actionMap_fst, Category.id_comp]
  · rw [actionMap_snd, galoisBase_one, Category.comp_id, Category.id_comp]

private theorem actionMap_mul (σ τ : K ≃ₐ[F] K) :
    actionMap X (σ * τ) = actionMap X σ ≫ actionMap X τ := by
  apply pullback.hom_ext
  · rw [actionMap_fst, Category.assoc, actionMap_fst, actionMap_fst]
  · rw [actionMap_snd, Category.assoc, actionMap_snd, ← Category.assoc, actionMap_snd,
      Category.assoc, galoisBase_mul]

/-- The right action on the underlying scheme induced by automorphisms of the scalars. -/
def galoisAction (σ : K ≃ₐ[F] K) : (baseChange K X).left ≅ (baseChange K X).left where
  hom := actionMap X σ
  inv := actionMap X σ⁻¹
  hom_inv_id := by rw [← actionMap_mul, mul_inv_cancel, actionMap_one]
  inv_hom_id := by rw [← actionMap_mul, inv_mul_cancel, actionMap_one]

@[reassoc]
theorem galoisAction_fst (σ : K ≃ₐ[F] K) :
    (galoisAction X σ).hom ≫ pullback.fst X.hom (fieldSpecMap F K) =
      pullback.fst X.hom (fieldSpecMap F K) := actionMap_fst X σ

@[reassoc]
theorem galoisAction_snd (σ : K ≃ₐ[F] K) :
    (galoisAction X σ).hom ≫ pullback.snd X.hom (fieldSpecMap F K) =
      pullback.snd X.hom (fieldSpecMap F K) ≫ galoisBase σ := actionMap_snd X σ

theorem galoisAction_one : galoisAction X (1 : K ≃ₐ[F] K) = Iso.refl _ :=
  Iso.ext (actionMap_one X)

theorem galoisAction_mul (σ τ : K ≃ₐ[F] K) :
    galoisAction X (σ * τ) = galoisAction X σ ≪≫ galoisAction X τ :=
  Iso.ext (actionMap_mul X σ τ)

theorem galoisAction_inv (σ : K ≃ₐ[F] K) :
    galoisAction X σ⁻¹ = (galoisAction X σ).symm := Iso.ext rfl

variable {X} {Y : Over (Spec (.of F))}

@[reassoc]
theorem galoisAction_naturality (f : X ⟶ Y) (σ : K ≃ₐ[F] K) :
    (galoisAction X σ).hom ≫ ((Over.pullback (fieldSpecMap F K)).map f).left =
      ((Over.pullback (fieldSpecMap F K)).map f).left ≫ (galoisAction Y σ).hom := by
  have hf : ((Over.pullback (fieldSpecMap F K)).map f).left ≫
      pullback.fst Y.hom (fieldSpecMap F K) =
      pullback.fst X.hom (fieldSpecMap F K) ≫ f.left := pullback.lift_fst _ _ _
  have hs : ((Over.pullback (fieldSpecMap F K)).map f).left ≫
      pullback.snd Y.hom (fieldSpecMap F K) =
      pullback.snd X.hom (fieldSpecMap F K) := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, hf, galoisAction_fst_assoc, Category.assoc, galoisAction_fst, hf]
  · rw [Category.assoc, hs, galoisAction_snd, Category.assoc, galoisAction_snd,
      ← Category.assoc, hs]

end
end Q484.Spread
